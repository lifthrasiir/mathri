"""Physical memory of a set of processes (macOS), for tools/leanw.

Prints `total private` in KiB for the given pids. RSS counts the shared pages of memory-mapped files
(the imported .olean files) once per process; the physical footprint is a process's own memory.
`total` is the sum of the footprints plus the largest shared part (RSS - footprint) once: for one
process it is its RSS, for several it does not count the shared .olean pages again for each.
Standard library only (ctypes on libproc).
"""
import ctypes
import subprocess
import sys

_lib = ctypes.CDLL('/usr/lib/libproc.dylib')


class _RusageV2(ctypes.Structure):  # struct rusage_info_v2: a uuid, then uint64 fields
    _fields_ = [('uuid', ctypes.c_uint8 * 16)] + [(f'f{i}', ctypes.c_uint64) for i in range(24)]


def usage(pid):
    """(rss, footprint) in bytes, or None if the process is gone."""
    ru = _RusageV2()
    if _lib.proc_pid_rusage(pid, 2, ctypes.byref(ru)) != 0:
        return None
    return ru.f6, ru.f7  # ri_resident_size, ri_phys_footprint


def measure(pids):
    """(total, private) in bytes: the footprints summed, plus the largest shared part once."""
    private = shared = 0
    for p in pids:
        u = usage(int(p))
        if u is None:
            continue
        rss, fp = u
        private += fp
        shared = max(shared, rss - fp)
    return private + shared, private


def tree(root):
    """`root` and all its descendants."""
    out = subprocess.run(['ps', '-A', '-o', 'pid=,ppid='], capture_output=True, text=True).stdout
    kids = {}
    for line in out.split('\n'):
        if line.strip():
            pid, ppid = map(int, line.split())
            kids.setdefault(ppid, []).append(pid)
    pids, todo = [], [root]
    while todo:
        p = todo.pop()
        pids.append(p)
        todo.extend(kids.get(p, []))
    return pids


def main():
    total, private = measure(sys.argv[1:])
    print(total // 1024, private // 1024)


if __name__ == '__main__':
    main()
