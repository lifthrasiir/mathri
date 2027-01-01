"""Processes and their physical memory, on macOS, Linux and Windows, for tools/runcap.py and
tools/buildpar.py.

`usage(pid)` is a process's resident memory and its own (private) memory. Resident memory counts the
shared pages of memory-mapped files (the imported .olean files) once per process; `measure(pids)` is
the sum of the private parts plus the largest shared part (resident - private) once: for one process
it is its resident memory, for several it does not count the shared .olean pages again for each.

    macOS    resident size and physical footprint (libproc);
    Linux    VmRSS and RssAnon + VmSwap (/proc/PID/status);
    Windows  working set and private bytes (GetProcessMemoryInfo; private bytes are committed, not
             necessarily resident).

Standard library only (ctypes, /proc, and `ps` and `vm_stat` on macOS).
As a script: `memtree.py PID...` prints `total private` in KiB; `memtree.py --available` prints the
available memory in KiB.
"""
import ctypes
import os
import signal
import subprocess
import sys
import time

if sys.platform == 'darwin':
    _lib = ctypes.CDLL('/usr/lib/libproc.dylib')

    class _RusageV2(ctypes.Structure):  # struct rusage_info_v2: a uuid, then uint64 fields
        _fields_ = [('uuid', ctypes.c_uint8 * 16)] + [(f'f{i}', ctypes.c_uint64) for i in range(24)]

    def usage(pid):
        """(resident, private) in bytes, or None if the process is gone."""
        ru = _RusageV2()
        if _lib.proc_pid_rusage(pid, 2, ctypes.byref(ru)) != 0:
            return None
        return ru.f6, ru.f7  # ri_resident_size, ri_phys_footprint

    def processes():
        """{pid: (parent pid, executable name)} of every process."""
        out = subprocess.run(['ps', '-A', '-o', 'pid=,ppid=,comm='], capture_output=True,
                             text=True).stdout
        procs = {}
        for line in out.splitlines():
            if line.strip():
                pid, ppid, comm = line.split(None, 2)
                procs[int(pid)] = int(ppid), os.path.basename(comm)
        return procs

    def available():
        """Memory available for new processes, in bytes: free, speculative and inactive pages."""
        out = subprocess.run(['vm_stat'], capture_output=True, text=True).stdout
        page = int(out.split('page size of ')[1].split()[0])
        pages = {}
        for line in out.splitlines()[1:]:
            k, _, v = line.partition(':')
            pages[k.strip().strip('"')] = int(v.strip().rstrip('.') or 0)
        return page * sum(pages.get(f'Pages {k}', 0) for k in ('free', 'speculative', 'inactive'))

elif sys.platform.startswith('linux'):
    def usage(pid):
        try:
            with open(f'/proc/{pid}/status') as f:
                kb = {k: int(v.split()[0]) for k, _, v in (line.partition(':') for line in f)
                      if k in ('VmRSS', 'RssAnon', 'VmSwap')}
        except (OSError, ValueError):
            return None
        if 'VmRSS' not in kb:  # a zombie
            return None
        return kb['VmRSS'] * 1024, (kb.get('RssAnon', 0) + kb.get('VmSwap', 0)) * 1024

    def processes():
        out = {}
        for d in os.listdir('/proc'):
            if d.isdigit():
                try:
                    with open(f'/proc/{d}/stat') as f:
                        stat = f.read()
                except OSError:
                    continue
                name, _, rest = stat.partition(' (')[2].rpartition(')')  # the name may hold ')'
                out[int(d)] = int(rest.split()[1]), name
        return out

    def available():
        with open('/proc/meminfo') as f:
            for line in f:
                if line.startswith('MemAvailable:'):
                    return int(line.split()[1]) * 1024
        raise OSError('no MemAvailable in /proc/meminfo')

elif sys.platform == 'win32':
    from ctypes import wintypes

    _k32 = ctypes.WinDLL('kernel32', use_last_error=True)
    _k32.OpenProcess.restype = wintypes.HANDLE
    _k32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    _k32.CloseHandle.argtypes = [wintypes.HANDLE]
    _k32.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
    _k32.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]

    class _MemCounters(ctypes.Structure):  # PROCESS_MEMORY_COUNTERS_EX
        _fields_ = [('cb', wintypes.DWORD), ('PageFaultCount', wintypes.DWORD)] + [
            (k, ctypes.c_size_t) for k in (
                'PeakWorkingSetSize', 'WorkingSetSize', 'QuotaPeakPagedPoolUsage',
                'QuotaPagedPoolUsage', 'QuotaPeakNonPagedPoolUsage', 'QuotaNonPagedPoolUsage',
                'PagefileUsage', 'PeakPagefileUsage', 'PrivateUsage')]

    class _ProcEntry(ctypes.Structure):  # PROCESSENTRY32W
        _fields_ = [('dwSize', wintypes.DWORD), ('cntUsage', wintypes.DWORD),
                    ('th32ProcessID', wintypes.DWORD), ('th32DefaultHeapID', ctypes.c_size_t),
                    ('th32ModuleID', wintypes.DWORD), ('cntThreads', wintypes.DWORD),
                    ('th32ParentProcessID', wintypes.DWORD), ('pcPriClassBase', ctypes.c_long),
                    ('dwFlags', wintypes.DWORD), ('szExeFile', ctypes.c_wchar * 260)]

    class _MemStatus(ctypes.Structure):  # MEMORYSTATUSEX
        _fields_ = [('dwLength', wintypes.DWORD), ('dwMemoryLoad', wintypes.DWORD)] + [
            (k, ctypes.c_uint64) for k in (
                'ullTotalPhys', 'ullAvailPhys', 'ullTotalPageFile', 'ullAvailPageFile',
                'ullTotalVirtual', 'ullAvailVirtual', 'ullAvailExtendedVirtual')]

    _QUERY_LIMITED = 0x1000  # PROCESS_QUERY_LIMITED_INFORMATION
    _k32.GetProcessTimes.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)] * 4

    def created(pid):
        """A process's creation time (FILETIME ticks), or None if it cannot be read."""
        h = _k32.OpenProcess(_QUERY_LIMITED, False, pid)
        if not h:
            return None
        try:
            t = [wintypes.FILETIME() for _ in range(4)]
            if not _k32.GetProcessTimes(h, *map(ctypes.byref, t)):
                return None
            return t[0].dwHighDateTime << 32 | t[0].dwLowDateTime
        finally:
            _k32.CloseHandle(h)

    def usage(pid):
        h = _k32.OpenProcess(_QUERY_LIMITED, False, pid)
        if not h:
            return None
        try:
            mc = _MemCounters()
            mc.cb = ctypes.sizeof(mc)
            if not _k32.K32GetProcessMemoryInfo(h, ctypes.byref(mc), mc.cb):
                return None
            return mc.WorkingSetSize, mc.PrivateUsage
        finally:
            _k32.CloseHandle(h)

    def processes():
        h = _k32.CreateToolhelp32Snapshot(2, 0)  # TH32CS_SNAPPROCESS
        if h in (None, wintypes.HANDLE(-1).value):
            raise ctypes.WinError(ctypes.get_last_error())
        out = {}
        try:
            e = _ProcEntry()
            e.dwSize = ctypes.sizeof(e)
            ok = _k32.Process32FirstW(h, ctypes.byref(e))
            while ok:
                out[e.th32ProcessID] = e.th32ParentProcessID, e.szExeFile.removesuffix('.exe')
                ok = _k32.Process32NextW(h, ctypes.byref(e))
        finally:
            _k32.CloseHandle(h)
        return out

    def available():
        ms = _MemStatus()
        ms.dwLength = ctypes.sizeof(ms)
        if not _k32.GlobalMemoryStatusEx(ctypes.byref(ms)):
            raise ctypes.WinError(ctypes.get_last_error())
        return ms.ullAvailPhys

else:
    raise ImportError(f'memtree: unsupported platform {sys.platform}')


def children(procs=None):
    """{pid: [child pids]} of every process (from `procs`, a `processes()` snapshot, if given).

    On Windows a process keeps the pid of its parent after the parent exits, and pids are reused:
    explorer.exe, whose parent exits at logon, would pass for the child of any later process with
    that pid, and `kill_tree` would kill the shell and everything under it. There a child counts
    only if its parent is alive and was created before it."""
    if procs is None:
        procs = processes()
    when = {}

    def born(pid):
        if pid not in when:
            when[pid] = created(pid)
        return when[pid]

    kids = {}
    for pid, (ppid, _) in procs.items():
        if pid == ppid:  # pid 0 on Windows, the idle process, is its own parent
            continue
        if sys.platform == 'win32':
            if ppid not in procs:
                continue
            tp, tc = born(ppid), born(pid)
            if tp is None or tc is None or tp > tc:
                continue
        kids.setdefault(ppid, []).append(pid)
    return kids


def tree(root, kids=None):
    """`root` and all its descendants (from `kids`, a `children()` snapshot, if given)."""
    if kids is None:
        kids = children()
    pids, todo, seen = [], [root], set()
    while todo:
        p = todo.pop()
        if p not in seen:  # Windows reuses pids, so a stale parent pid can make a cycle
            seen.add(p)
            pids.append(p)
            todo.extend(kids.get(p, []))
    return pids


def measure(pids):
    """(total, private) in bytes: the private parts summed, plus the largest shared part once."""
    private = shared = 0
    for p in pids:
        u = usage(int(p))
        if u is None:
            continue
        rss, own = u
        private += own
        shared = max(shared, rss - own)
    return private + shared, private


def _signal(pids, sig):
    for p in pids:
        try:
            os.kill(p, sig)  # TerminateProcess on Windows, whatever the signal
        except OSError:
            pass


def kill_tree(root, grace=1.0):
    """Kill `root` and its descendants: SIGTERM, then after `grace` seconds SIGKILL (on Windows,
    TerminateProcess at once)."""
    pids = tree(root)
    if sys.platform == 'win32' or grace <= 0:
        _signal(pids, getattr(signal, 'SIGKILL', signal.SIGTERM))
        return
    _signal(pids, signal.SIGTERM)
    time.sleep(grace)
    _signal(pids + [p for p in tree(root) if p not in pids], signal.SIGKILL)


def main():
    if sys.argv[1:] == ['--available']:
        print(available() // 1024)
    else:
        total, private = measure(sys.argv[1:])
        print(total // 1024, private // 1024)


if __name__ == '__main__':
    main()
