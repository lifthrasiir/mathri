/* Core cycles for tests/bench_table.c, on macOS, Linux and Windows, AArch64 and x86-64, on a machine that does
 * other work at the same time. docs/timings.md tells the method.
 *
 * Where the cycles come from (cyc_source):
 *   counter  the core's own count: proc_pid_rusage on macOS, perf_event_open on Linux (user mode only; it needs
 *            /proc/sys/kernel/perf_event_paranoid <= 2);
 *   clock    where there is none that an ordinary process can read (Windows, most virtual machines): the time,
 *            by the TSC on x86, times the clock, which is measured right before and after by a chain of
 *            dependent instructions of known latency. MATHRI_BENCH_CYCLES=clock in the environment takes it
 *            anywhere, to compare the two.
 *
 * What disturbs a timing, and what is done about it:
 *   another process or an interrupt takes the core: the inputs are timed in chunks of a fraction of a
 *            millisecond, most of which nothing interrupts; the time of each chunk is the minimum over its
 *            repetitions, and that of the function the sum over the chunks;
 *   another process runs on the other thread of the core (SMT), or this one on an efficiency core: more cycles
 *            pass, and the counter counts them. The gauge below tells: it is taken before and after each
 *            chunk, and a chunk with a bad one is timed again; after many of them the process moves to
 *            another core (not on macOS, which has no affinity);
 *   the clock changes: a chunk with two different clocks before and after it is timed again.
 * What cannot be helped, such as every core's other thread being busy, is reported: the share of the chunks
 * that were timed undisturbed is a column of the output. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__x86_64__)
#include <cpuid.h>
#include <x86intrin.h>
#elif !defined(__aarch64__)
#error "bench_cycles.h: x86-64 or AArch64 only"
#endif
#if defined(__APPLE__)
#include <libproc.h>
#include <pthread.h>
#include <unistd.h>
#elif defined(__linux__)
#include <linux/perf_event.h>
#include <sched.h>
#include <sys/syscall.h>
#include <unistd.h>
#elif defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#endif

/* ---- Time ---- */
#ifdef _WIN32
static double now(void){ static double s=0; LARGE_INTEGER v;
  if(s==0){ QueryPerformanceFrequency(&v); s=1.0/(double)v.QuadPart; }
  QueryPerformanceCounter(&v); return (double)v.QuadPart*s; }
#elif defined(__APPLE__) /* its CLOCK_MONOTONIC counts microseconds */
static double now(void){ return 1e-9*(double)clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
#else
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return (double)t.tv_sec+1e-9*(double)t.tv_nsec; }
#endif
/* The finest time there is, in a unit of its own. The fences keep the timed instructions between the readings. */
#if defined(__x86_64__)
static inline uint64_t ticks(void){ _mm_lfence(); uint64_t t=__rdtsc(); _mm_lfence(); return t; }
#elif defined(__APPLE__)
static inline uint64_t ticks(void){ return clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
#else
static inline uint64_t ticks(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return (uint64_t)t.tv_sec*1000000000u+(uint64_t)t.tv_nsec; }
#endif

/* ---- The gauge: the clock, and whether the core is ours alone ---- */
/* chain: CHAIN cycles, whatever else the core does, as each instruction waits for the one before it. On x86 64-bit
   multiplications, 3 cycles each on every Intel and AMD core of the last 15 years; not additions of
   constants, which recent Intel cores carry out several at a time when they rename registers. The other thread of
   the core hardly slows it down: it asks for an instruction every third cycle.
   wide: as many instructions at a time as the core can take, which another thread on the core or a narrower
   core slows down. How many cycles it takes is not known, only that the least seen is that of a free core. */
#if defined(__x86_64__)
#define CHAIN (3*8*768)
static void chain(void){ uint64_t x=3, n=768;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 8\n\timulq %0,%0\n\t.endr\n\tdecq %1\n\tjnz 1b":"+r"(x),"+r"(n)::"cc"); }
/* CHAIN cycles again, by another instruction, to check the latency of the first */
static void chain2(void){ uint64_t x=3, y=5, n=768;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 24\n\txorq %2,%0\n\t.endr\n\tdecq %1\n\tjnz 1b":"+r"(x),"+r"(n):"r"(y):"cc"); }
static void wide(void){ uint64_t n=512, y=5;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 8\n\txorq %1,%%rax\n\txorq %1,%%rcx\n\txorq %1,%%rdx\n\txorq %1,%%rsi\n\t"
    "xorq %1,%%rdi\n\txorq %1,%%r8\n\txorq %1,%%r9\n\txorq %1,%%r10\n\t.endr\n\tdecq %0\n\tjnz 1b"
    :"+r"(n):"r"(y):"rax","rcx","rdx","rsi","rdi","r8","r9","r10","cc"); }
#else
#define CHAIN (16*2048)
static void chain(void){ uint64_t x=0, n=2048;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 16\n\tadd %0,%0,#1\n\t.endr\n\tsubs %1,%1,#1\n\tb.ne 1b":"+r"(x),"+r"(n)::"cc"); }
static void chain2(void){ uint64_t x=0, y=5, n=2048;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 16\n\teor %0,%0,%2\n\t.endr\n\tsubs %1,%1,#1\n\tb.ne 1b":"+r"(x),"+r"(n):"r"(y):"cc"); }
static void wide(void){ uint64_t n=2048;
  __asm__ volatile(".p2align 6\n1:\n\t.rept 8\n\tadd x0,x0,#1\n\tadd x1,x1,#1\n\tadd x2,x2,#1\n\tadd x3,x3,#1\n\t"
    "add x4,x4,#1\n\tadd x5,x5,#1\n\tadd x6,x6,#1\n\tadd x7,x7,#1\n\tadd x8,x8,#1\n\tadd x9,x9,#1\n\t.endr\n\tsubs %0,%0,#1\n\tb.ne 1b"
    :"+r"(n)::"x0","x1","x2","x3","x4","x5","x6","x7","x8","x9","cc"); }
#endif
/* rate: cycles per tick. width: the time of wide over that of chain. ok: the two best of each agree, so that no
   interruption is in them. */
typedef struct { double rate, width; int ok; } gauge;
static double tick_ovh=0; /* the ticks between two readings with nothing between them */
static void two_least(double v, double *a){ if(v<a[0]){ a[1]=a[0]; a[0]=v; } else if(v<a[1]) a[1]=v; }
static double tick_time(void (*f)(void)){ uint64_t t=ticks(); f(); return (double)(ticks()-t)-tick_ovh; }
static gauge gauge_take(int rounds){ double c[2]={1e30,1e30}, w[2]={1e30,1e30}; gauge g;
  for(int k=0;k<rounds;k++){ two_least(tick_time(chain),c); two_least(tick_time(wide),w); }
  g.rate=CHAIN/c[0]; g.width=w[0]/c[0]; g.ok=c[1]<=c[0]*1.01 && w[1]<=w[0]*1.02;
  return g; }
/* The width of a free core: the lowest that has come up a few times, in this process or, by MATHRI_BENCH_WIDTH, in one
   before it. Not the least of all, as a clock that rises at the wrong moment gives one that is too low, once in
   some 10,000; nor a fixed share of all, as on a busy machine almost all are of a shared core. */
static double width_free=1e30, width_before=1e30;
static int gauge_good(gauge g){ enum { BINS=1024 }; /* of 0.5% each, from 1/16 up */
  static unsigned hist[BINS], all=0;
  if(!g.ok) return 0;
  int b=(int)(log(g.width*16)/log(1.005)), low=-1; hist[b<0?0:b>=BINS-1?BINS-2:b]++; all++;
  const unsigned need=all/20000>8?all/20000:8;
  for(b=0;b<BINS-1;b++){ if(low<0 && hist[b]) low=b;
    if(hist[b]+hist[b+1]>=need) break; }
  if(b==BINS-1) b=low;
  width_free=exp((b+1)*log(1.005))/16; if(width_before<width_free) width_free=width_before;
  return g.width<=width_free*1.05; }

/* ---- The core to run on ---- */
#if defined(__linux__) || defined(_WIN32)
#if defined(__linux__)
static cpu_set_t cpus;
#define NCPUS CPU_SETSIZE
static void cpus_init(void){ if(sched_getaffinity(0,sizeof cpus,&cpus)) CPU_ZERO(&cpus); }
static int cpu_ours(int k){ return CPU_ISSET(k,&cpus); }
static int cpu_pin(int k){ cpu_set_t s; CPU_ZERO(&s); CPU_SET(k,&s); return !sched_setaffinity(0,sizeof s,&s); }
#else
static DWORD_PTR cpus;
static void guard_init(void);
#define NCPUS ((int)(8*sizeof(DWORD_PTR)))
static void cpus_init(void){ DWORD_PTR sys;
  if(!GetProcessAffinityMask(GetCurrentProcess(),&cpus,&sys)) cpus=0;
  SetPriorityClass(GetCurrentProcess(),HIGH_PRIORITY_CLASS); /* needs no privilege */
  guard_init(); }
static int cpu_ours(int k){ return (int)(cpus>>k&1); }
/* The guard, with MATHRI_BENCH_GUARD=1 in the environment: a thread at high priority on the other thread of our core,
   so that the system runs nothing else there, which sleeps in the processor, not in the system (mwaitx on AMD,
   tpause on Intel, else pause). Not by default, as what the core splits between two threads stays split: on Zen 5
   the throughputs are 20% higher at the median, up to 80%, which the gauge does not see. The timings are
   comparable only with guarded ones, but with those even when all cores are busy. */
static volatile LONG guard_want=-1, guard_at=-1; static int guard_how=0; /* 0 none, 1 pause, 2 mwaitx, 3 tpause */
static DWORD WINAPI guard_main(LPVOID a){ (void)a;
  SetThreadPriority(GetCurrentThread(),THREAD_PRIORITY_HIGHEST);
  for(;;){ const LONG k=guard_want;
    if(k!=guard_at){ SetThreadAffinityMask(GetCurrentThread(),(DWORD_PTR)1<<k); guard_at=k; }
    if(guard_how==2){ __asm__ volatile(".byte 0x0f,0x01,0xfa"::"a"(&guard_want),"c"(0),"d"(0)); /* monitorx */
      if(guard_want==k) __asm__ volatile(".byte 0x0f,0x01,0xfb"::"a"(0),"b"(1<<20),"c"(2)); } /* mwaitx, 2^20 ticks at most */
    else if(guard_how==3){ const uint64_t t=__rdtsc()+100000;
      __asm__ volatile(".byte 0x66,0x0f,0xae,0xf1"::"c"(0),"a"((uint32_t)t),"d"((uint32_t)(t>>32)):"cc"); } /* tpause ecx */
    else for(int i=0;i<100;i++) _mm_pause(); }
  return 0; }
static DWORD_PTR guard_mask(int k){ static SYSTEM_LOGICAL_PROCESSOR_INFORMATION p[1024]; static DWORD n=0; /* the core of k */
  if(!n){ DWORD l=sizeof p; if(!GetLogicalProcessorInformation(p,&l)) return 0; n=l/sizeof *p; }
  for(DWORD i=0;i<n;i++) if(p[i].Relationship==RelationProcessorCore && p[i].ProcessorMask>>k&1) return p[i].ProcessorMask;
  return 0; }
static void guard_move(int k){ if(!guard_how) return;
  const DWORD_PTR m=guard_mask(k)&~((DWORD_PTR)1<<k); if(!m) return; /* no other thread */
  int o=0; while(!(m>>o&1)) o++;
  guard_want=o; { static HANDLE h=0; if(!h) h=CreateThread(0,0,guard_main,0,0,0); }
  const double t=now(); while(guard_at!=o && now()-t<0.05) _mm_pause(); }
static void guard_init(void){ const char *e=getenv("MATHRI_BENCH_GUARD"); unsigned a,b,c,d;
  SetThreadPriority(GetCurrentThread(),THREAD_PRIORITY_HIGHEST);
  if(!e || strcmp(e,"1")) return;
  guard_how=1;
  if(__get_cpuid_count(7,0,&a,&b,&c,&d) && c>>5&1) guard_how=3;
  if(__get_cpuid(0x80000001,&a,&b,&c,&d) && c>>29&1) guard_how=2; }
static int cpu_pin(int k){ if(!SetThreadAffinityMask(GetCurrentThread(),(DWORD_PTR)1<<k)) return 0;
  guard_move(k); return 1; }
#endif
static int cpu_at=-1;
/* Move to a free core: the next one that is as good as the best seen, or else the best of all. The first time
   (cpu_at < 0) all are tried. From the last down, as systems tend to put their own work on the first. */
static void cpu_choose(void){ int first=cpu_at<0, from=first?NCPUS:cpu_at, best=-1; double w=1e30;
  for(int j=1;j<=NCPUS;j++){ int k=((from-j)%NCPUS+NCPUS)%NCPUS;
    if(!cpu_ours(k) || !cpu_pin(k)) continue;
    gauge g=gauge_take(4); int good=gauge_good(g);
    if(g.ok && g.width<w){ w=g.width; best=k; }
    if(good && !first){ best=k; break; } }
  if(best<0) best=cpu_at;
  if(best>=0 && cpu_pin(best)) cpu_at=best; }
#else
static void cpus_init(void){ pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE,0); } /* a performance core */
static void cpu_choose(void){ gauge_good(gauge_take(4)); }
#endif

/* ---- The counter ---- */
static int cyc_counter=0; /* whether there is one */
#if defined(__APPLE__)
static void counter_open(void){}
/* its cycles so far, or -1 */
static double counter(void){ struct rusage_info_v4 r;
  return proc_pid_rusage(getpid(),RUSAGE_INFO_V4,(rusage_info_t *)&r) ? -1 : (double)r.ri_cycles; }
#elif defined(__linux__)
static int cyc_fd=-1;
static void counter_open(void){ struct perf_event_attr a; memset(&a,0,sizeof a); a.type=PERF_TYPE_HARDWARE; a.size=sizeof a;
  a.config=PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel=1; a.exclude_hv=1;
  a.pinned=1; /* never shared with other events in turns */
  cyc_fd=(int)syscall(SYS_perf_event_open,&a,0,-1,-1,0); }
static double counter(void){ uint64_t v; return cyc_fd>=0 && read(cyc_fd,&v,sizeof v)==(ssize_t)sizeof v ? (double)v : -1; }
#else
static void counter_open(void){}
static double counter(void){ return -1; }
#endif
static double counter_ovh=0;
static const char *cyc_source(void){ return cyc_counter ? "counter" : "clock"; }

static double cyc_patience=0.3; /* seconds more for the chunks of a function never timed undisturbed */
static void cyc_init(void){ const char *e;
  if((e=getenv("MATHRI_BENCH_WIDTH")) && atof(e)>0) width_before=atof(e);
  if((e=getenv("MATHRI_BENCH_PATIENCE"))) cyc_patience=atof(e);
  double o=1e30; for(int k=0;k<1000;k++){ uint64_t t=ticks(); double d=(double)(ticks()-t); if(d<o) o=d; }
  tick_ovh=o;
  cpus_init(); cpu_choose();
  /* The two chains must take the same time, or the latency assumed is wrong on this core. Compared only while the core
     is free, one right after the other: the second, which wants an instruction every cycle, yields to another thread. */
  double r[51]; int n=0;
  for(int k=0;k<5000 && n<51;k++){ if(!gauge_good(gauge_take(2))) continue;
    const double q=tick_time(chain)/tick_time(chain2); if(!gauge_good(gauge_take(2))) continue;
    int i=n++; for(;i>0 && r[i-1]>q;i--) r[i]=r[i-1];
    r[i]=q; }
  if(n<51) fprintf(stderr,"bench_table: no free core long enough to check the chains that measure the clock\n");
  else if(r[25]<0.98 || r[25]>1.02) fprintf(stderr,"bench_table: the chains that measure the clock disagree by a factor of %.3f\n",r[25]);
  /* the counter must count the chain, which it does not in some virtual machines, or on a core of another kind */
  e=getenv("MATHRI_BENCH_CYCLES");
  if(!e || strcmp(e,"clock")){ counter_open();
    if(counter()>=0){ double c=1e30; o=1e30;
      for(int k=0;k<200;k++){ double x=counter(), y=counter(); if(y-x<o) o=y-x; }
      for(int k=0;k<50;k++){ double x=counter(); chain(); double y=counter()-x-o; if(y<c) c=y; }
      cyc_counter=c>0.97*CHAIN && c<1.03*CHAIN; counter_ovh=o;
      if(!cyc_counter) fprintf(stderr,"bench_table: the counter gives %.0f cycles for %d: not used\n",c,CHAIN); }
#ifdef __linux__
    if(!cyc_counter) fprintf(stderr,"bench_table: no cycle counter (a virtual machine, or /proc/sys/kernel/perf_event_paranoid > 2)\n");
#endif
  } }

/* ---- Timing in chunks ---- */
/* for(meas m=meas_new(); meas_next(&m,shuffle,bits); meas_end(&m)) <the function on the inputs m.lo to m.hi - 1>;
   then meas_cycles(&m), meas_time(&m) (in seconds), for all NA inputs, and meas_clean(&m).
   A chunk always has the same inputs, shuffled among themselves before each repetition, so that the minimum of
   each is of the same work, and no sequence of inputs repeats. */
#ifndef MATHRI_BENCH_REPS
#define MATHRI_BENCH_REPS 3
#endif
#define NA (1<<18)
#define CHUNK_MIN 256
#define PILOT 4096
#define CHUNKS (NA/CHUNK_MIN)
typedef struct { double c[2], dirty, t, w; int clean; } chunk; /* the two least counts undisturbed, the least disturbed; the width of the first */
typedef struct { int lo, hi, len, n, at, pass, pilots; double est, t0, spent, left; gauge g; uint64_t k0; double c0, s0; } meas;
static chunk chunks[CHUNKS];
static int bad_run=0; /* the disturbed chunks since the last that was not */
static meas meas_new(void){ meas m; memset(&m,0,sizeof m); m.est=1e30; return m; }
static int chunk_done(const chunk *c){ return c->clean>=2 && c->c[1]<=c->c[0]*1.03; }
static void meas_start(meas *m){
  if(m->pilots>=0){ m->k0=ticks(); return; }
  m->g=gauge_take(cyc_counter?3:4); m->s0=now(); if(cyc_counter) m->c0=counter(); m->k0=ticks(); }
static int meas_next(meas *m, void (*shuf)(int,int,int), int bits){
  if(m->pilots>=0 && m->pilots<3 && !(m->pilots && m->est*PILOT>4e7)){ /* how long the chunks should be */
    m->lo=0; m->hi=PILOT; shuf(bits,0,PILOT); meas_start(m); return 1; }
  if(m->pilots>=0){ m->pilots=-1; m->t0=now();
    const double want=cyc_counter ? 1<<18 : CHAIN>20000 ? 1<<20 : 1<<19; /* cycles */
    for(m->len=CHUNK_MIN; m->len<NA && m->est*m->len<want; m->len*=2);
    m->n=NA/m->len; m->at=-1; m->pass=0;
    for(int i=0;i<m->n;i++) chunks[i]=(chunk){{1e30,1e30},1e30,1e30,99,0}; }
  for(;;){ if(++m->at==m->n){ m->at=0; m->pass++;
      if(m->pass==MATHRI_BENCH_REPS) m->spent=now()-m->t0;
      if(m->pass>=MATHRI_BENCH_REPS){ int todo=0, dirty=0;
        for(int i=0;i<m->n;i++){ todo+=!chunk_done(&chunks[i]); dirty+=!chunks[i].clean; }
        const double more=now()-m->t0-m->spent;
        if(!todo || more>(dirty && cyc_patience>m->spent ? cyc_patience : m->spent)) return 0; } }
    if(m->pass<MATHRI_BENCH_REPS || !chunk_done(&chunks[m->at])) break; }
  m->lo=m->at*m->len; m->hi=m->lo+m->len; shuf(bits,m->lo,m->hi);
  { static double next=0; /* where all cores are busy, the search takes long: 5% of the time at most */
    if(bad_run>=8 && now()>=next){ const double t=now(); cpu_choose(); bad_run=0; next=now()+20*(now()-t); } }
  meas_start(m); return 1; }
static void meas_end(meas *m){ const uint64_t k1=ticks();
  if(m->pilots>=0){ static double rate=0; if(rate==0) rate=gauge_take(4).rate;
    const double e=((double)(k1-m->k0)-tick_ovh)*rate/PILOT; if(e<m->est) m->est=e;
    m->pilots++; return; }
  const double c1=cyc_counter?counter():0, s1=now(); const gauge g=gauge_take(cyc_counter?3:4);
  const double c=cyc_counter ? c1-m->c0-counter_ovh : ((double)(k1-m->k0)-tick_ovh)*0.5*(m->g.rate+g.rate);
  const int a=gauge_good(m->g), b=gauge_good(g);
  const int ok=a && b && (cyc_counter || (g.rate<=1.01*m->g.rate && m->g.rate<=1.01*g.rate));
  chunk *h=&chunks[m->at];
  if(ok){ if(c<h->c[0]) h->w=m->g.width>g.width?m->g.width:g.width;
    two_least(c,h->c); h->clean++; bad_run=0; } else { if(c<h->dirty) h->dirty=c; bad_run++; }
  if(s1-m->s0<h->t) h->t=s1-m->s0; }
static double meas_cycles(const meas *m){ double s=0; for(int i=0;i<m->n;i++) s+=chunks[i].clean?chunks[i].c[0]:chunks[i].dirty; return s; }
static double meas_time(const meas *m){ double s=0; for(int i=0;i<m->n;i++) s+=chunks[i].t; return s; }
/* the percentage of the chunks that were timed undisturbed */
static double meas_clean(const meas *m){ int s=0; for(int i=0;i<m->n;i++) s+=chunks[i].clean>0; return 100.0*s/m->n; }
/* the width that 90% of the chunks do not exceed: whether it was a free core's may turn out later */
static int width_order(const void *a, const void *b){ const double x=*(const double*)a, y=*(const double*)b; return (x>y)-(x<y); }
static double meas_width(const meas *m){ static double w[CHUNKS]; for(int i=0;i<m->n;i++) w[i]=chunks[i].w;
  qsort(w,m->n,sizeof *w,width_order); return w[(m->n*9-1)/10]; }
/* one line on the standard error, which tools/bench/bench_table.py reads */
static void cyc_report(void){ int guard=0;
#ifdef _WIN32
  guard=guard_how;
#endif
  fprintf(stderr,"cycles: %s, width %.4f%s\n",cyc_source(),width_free,guard?", guarded":""); }
