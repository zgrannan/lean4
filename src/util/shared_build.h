/*
Copyright (c) 2026 Zack Grannan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once

#include <array>
#include <atomic>
#include <cerrno>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iterator>
#include <map>
#include <new>
#include <vector>
#include <fcntl.h>
#include <poll.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/signalfd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

namespace lean::shared_build {

[[noreturn]] static void fail(char const * reason) {
    std::fprintf(stderr, "shared Lean: %s\n", reason);
    _exit(EXIT_FAILURE);
}

template<typename T> static T checked(T result, char const * operation) {
    if (result < 0) {
        std::perror(operation);
        _exit(EXIT_FAILURE);
    }
    return result;
}

static void close_fd(int fd) {
    checked(close(fd), "close");
}

// Linux lists abstract socket names in /proc/net/unix. Only the prefix is public.
constexpr char key_env[] = "LEAN_SHARED_BUILD";
constexpr size_t name_length = 16;
constexpr size_t secret_length = 32;
using build_key = std::array<char, name_length + secret_length + 1>;

static build_key new_key() {
    build_key key{};
    auto size = key.size() - 1;
    if (checked(getrandom(key.data(), size, 0), "getrandom") != static_cast<ssize_t>(size))
        fail("incomplete build key");
    for (size_t i = 0; i < size; ++i)
        key[i] = "0123456789abcdef"[key[i] & 0xf];
    return key;
}

static int endpoint(build_key const & key, int (*attach)(int, sockaddr const *, socklen_t)) {
    int fd = checked(socket(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0), "socket");
    sockaddr_un address{};
    address.sun_family = AF_UNIX;
    std::memcpy(address.sun_path + 1, key.data(), name_length);
    checked(attach(fd, reinterpret_cast<sockaddr *>(&address), sizeof(address)), "shared Lean socket");
    return fd;
}

static bool same_user(int fd) {
    ucred peer{};
    socklen_t size = sizeof(peer);
    checked(getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &peer, &size), "SO_PEERCRED");
    return peer.uid == geteuid();
}

struct request {
    build_key key;
    int argc;
    int envc;
};

// A descriptor for "." preserves the working directory even across renames.
using descriptors = std::array<int, 4>;
struct handshake {
    alignas(cmsghdr) unsigned char control[CMSG_SPACE(sizeof(descriptors))]{};
    iovec payload;
    msghdr header{};

    explicit handshake(request & req) : payload{&req, sizeof(req)} {
        header.msg_iov = &payload;
        header.msg_iovlen = 1;
        header.msg_control = control;
        header.msg_controllen = sizeof(control);
    }

    void send_to(int fd) {
        int cwd = checked(open(".", O_DIRECTORY | O_PATH | O_CLOEXEC), "open cwd");
        descriptors fds{STDIN_FILENO, STDOUT_FILENO, STDERR_FILENO, cwd};
        auto c = CMSG_FIRSTHDR(&header);
        c->cmsg_level = SOL_SOCKET;
        c->cmsg_type = SCM_RIGHTS;
        c->cmsg_len = CMSG_LEN(sizeof(fds));
        std::memcpy(CMSG_DATA(c), fds.data(), sizeof(fds));
        if (checked(sendmsg(fd, &header, MSG_NOSIGNAL), "sendmsg") != sizeof(request))
            fail("incomplete request");
        close_fd(cwd);
    }

    void receive(int fd, build_key const & key) {
        if (checked(recvmsg(fd, &header, MSG_CMSG_CLOEXEC), "recvmsg") != sizeof(request) ||
            static_cast<request *>(payload.iov_base)->key != key)
            fail("invalid build request");
        auto c = CMSG_FIRSTHDR(&header);
        if (!c || c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS ||
            c->cmsg_len != CMSG_LEN(sizeof(descriptors)) || (header.msg_flags & (MSG_CTRUNC | MSG_TRUNC)))
            fail("missing worker descriptors");
        descriptors fds;
        std::memcpy(fds.data(), CMSG_DATA(c), sizeof(fds));
        for (int i = STDIN_FILENO; i <= STDERR_FILENO; ++i)
            checked(dup2(fds[i], i), "dup2");
        checked(fchdir(fds.back()), "fchdir");
        for (int source : fds) close_fd(source);
    }
};

static void send_strings(int fd, char ** strings) {
    for (; *strings; ++strings) {
        size_t size = std::strlen(*strings) + 1;
        if (checked(send(fd, *strings, size, MSG_NOSIGNAL), "send") != static_cast<ssize_t>(size))
            fail("incomplete argument");
    }
}

struct strings {
    std::vector<std::vector<char>> storage;
    std::vector<char *> pointers;

    strings(int fd, int count) : storage(count), pointers(count + 1, nullptr) {
        for (int i = 0; i < count; ++i) {
            auto n = checked(recv(fd, nullptr, 0, MSG_PEEK | MSG_TRUNC), "peek argument");
            if (!n) fail("client disconnected");
            storage[i].resize(n);
            pointers[i] = storage[i].data();
            if (checked(recv(fd, pointers[i], n, 0), "receive argument") != n || storage[i].back())
                fail("invalid argument");
        }
    }
};

static int client(int argc, char ** argv) {
    auto env = std::getenv(key_env);
    request req{};
    if (!env || std::strlen(env) != req.key.size() - 1)
        fail("--shared-worker requires a shared build");
    std::memcpy(req.key.data(), env, req.key.size());
    checked(unsetenv(key_env), "unsetenv");
    int fd = endpoint(req.key, connect);
    if (!same_user(fd)) fail("unexpected compiler owner");
    req.argc = argc;
    while (environ[req.envc]) ++req.envc;
    handshake(req).send_to(fd);
    send_strings(fd, argv);
    send_strings(fd, environ);
    int status;
    if (checked(recv(fd, &status, sizeof(status), 0), "receive status") != sizeof(status))
        fail("compiler parent disconnected");
    close_fd(fd);
    return status;
}

struct statistics {
    static_assert(std::atomic<unsigned>::is_always_lock_free);
    std::atomic<unsigned> imports{0};
    std::atomic<unsigned> plugins{0};
};
static statistics * stats;

static void reused(bool has_plugins) {
    ++stats->imports;
    if (has_plugins) ++stats->plugins;
}

using compiler = int (*)(int, char **);
[[noreturn]] static void worker(int fd, build_key const & key, compiler compile) {
    request req{};
    handshake(req).receive(fd, key);
    strings args(fd, req.argc);
    strings env(fd, req.envc);
    close_fd(fd);
    environ = env.pointers.data();
    std::exit(compile(req.argc, args.pointers.data()));
}

static int exit_code(int status) {
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (!WIFSIGNALED(status)) fail("unexpected child state");
    std::fprintf(stderr, "shared Lean: child killed by signal %d\n", WTERMSIG(status));
    return 128 + WTERMSIG(status);
}

static pid_t spawn(sigset_t const & original) {
    pid_t parent = getpid();
    auto pid = checked(fork(), "fork");
    if (pid == 0) {
        checked(prctl(PR_SET_PDEATHSIG, SIGKILL), "PR_SET_PDEATHSIG");
        if (getppid() != parent) fail("compiler parent exited");
        checked(sigprocmask(SIG_SETMASK, &original, nullptr), "restore signal mask");
    }
    return pid;
}

struct build {
    build_key key = new_key();
    int server = endpoint(key, bind);
    sigset_t original;
    int signals;
    pid_t lake;
    std::map<pid_t, int> clients;
    unsigned workers = 0;

    explicit build(char ** command) {
        checked(listen(server, SOMAXCONN), "listen");
        sigset_t mask;
        checked(sigemptyset(&mask), "sigemptyset");
        for (int sig : {SIGCHLD, SIGINT, SIGTERM, SIGHUP, SIGQUIT})
            checked(sigaddset(&mask, sig), "sigaddset");
        checked(sigprocmask(SIG_BLOCK, &mask, &original), "block signals");
        signals = checked(signalfd(-1, &mask, SFD_CLOEXEC), "signalfd");
        lake = spawn(original);
        if (lake == 0) {
            checked(setenv(key_env, key.data(), 1), "setenv");
            checked(execvp(command[0], command), "execvp");
        }
    }

    void start(compiler compile) {
        int fd = checked(accept4(server, nullptr, nullptr, SOCK_CLOEXEC), "accept");
        if (!same_user(fd)) {
            close_fd(fd);
            return;
        }
        auto pid = spawn(original);
        if (pid == 0) {
            close_fd(server);
            close_fd(signals);
            for (auto const & entry : clients) close_fd(entry.second);
            worker(fd, key, compile);
        }
        clients.emplace(pid, fd);
        ++workers;
    }

    void finish(pid_t pid, int status) {
        int fd = clients.at(pid);
        int code = exit_code(status);
        auto n = send(fd, &code, sizeof(code), MSG_NOSIGNAL);
        // Lake can cancel a job while the compiler is exiting.
        if (n != sizeof(code) && !(n < 0 && (errno == EPIPE || errno == ECONNRESET)))
            fail("cannot return worker status");
        close_fd(fd);
        clients.erase(pid);
    }

    int shutdown(int code) {
        close_fd(server);
        close_fd(signals);
        for (auto const & [pid, fd] : clients) {
            checked(kill(pid, SIGKILL), "stop worker");
            close_fd(fd);
        }
        for (auto const & entry : clients)
            checked(waitpid(entry.first, nullptr, 0), "wait for worker");
        checked(sigprocmask(SIG_SETMASK, &original, nullptr), "restore signal mask");
        if (code == 0 && !clients.empty()) fail("build exited with active workers");
        return code;
    }

    int run(compiler compile) {
        for (;;) {
            std::vector<pollfd> events{{server, POLLIN, 0}, {signals, POLLIN, 0}};
            for (auto const & entry : clients)
                events.push_back({entry.second, POLLRDHUP, 0});
            checked(poll(events.data(), events.size(), -1), "poll");
            auto event = events.begin() + 2;
            for (auto const & entry : clients) {
                if (event++->revents) checked(kill(entry.first, SIGKILL), "cancel worker");
            }
            if (events[1].revents) {
                signalfd_siginfo info{};
                if (checked(read(signals, &info, sizeof(info)), "read signal") != sizeof(info))
                    fail("incomplete signal");
                if (info.ssi_signo != SIGCHLD) {
                    checked(kill(lake, SIGKILL), "stop build");
                    checked(waitpid(lake, nullptr, 0), "wait for build");
                    return shutdown(128 + info.ssi_signo);
                }
                int status;
                while (auto pid = checked(waitpid(-1, &status, WNOHANG), "waitpid")) {
                    if (pid == lake) return shutdown(exit_code(status));
                    finish(pid, status);
                }
            }
            if (events[0].revents) start(compile);
        }
    }
};

static int serve(int, char ** argv, compiler compile) {
    std::filesystem::directory_iterator threads("/proc/self/task");
    if (std::distance(threads, std::filesystem::directory_iterator{}) != 1)
        fail("compiler parent must remain single-threaded");
    void * data = mmap(nullptr, sizeof(statistics), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (data == MAP_FAILED) fail("cannot allocate shared counters");
    stats = new (data) statistics;
    build session(argv);
    int code = session.run(compile);
    std::fprintf(stderr, "shared Lean: %u workers, %u reused imports, %u with plugins\n",
                 session.workers, stats->imports.load(), stats->plugins.load());
    checked(munmap(data, sizeof(statistics)), "munmap");
    return code;
}

} // namespace lean::shared_build
