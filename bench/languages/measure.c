// Start with a small process so the Python driver's RSS cannot set the child's peak.
#define _GNU_SOURCE
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return 1000000000LL * t.tv_sec + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    long long start = now_ns();
    pid_t pid = fork();
    if (pid < 0) return 3;
    if (pid == 0) {
        alarm(60);
        execl(argv[1], argv[1], (char *)NULL);
        _exit(127);
    }
    int status;
    struct rusage r;
    if (wait4(pid, &status, 0, &r) != pid) return 4;
    if (!WIFEXITED(status) || WEXITSTATUS(status)) {
        fprintf(stderr, "Child wait status %d\n", status);
        return 5;
    }
    long long cpu = 1000000LL * (r.ru_utime.tv_sec + r.ru_stime.tv_sec)
                    + r.ru_utime.tv_usec + r.ru_stime.tv_usec;
    fprintf(stderr, "usage %lld %lld %ld %ld %ld\n", cpu, now_ns() - start,
            r.ru_maxrss, r.ru_minflt, r.ru_majflt);
}
