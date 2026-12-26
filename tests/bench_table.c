/* The tables of README.md and docs/: the latency (per call, each input depending on the previous result)
 * and the throughput (per element) of every program of mathri.h, mathri_special.h and mathri_complex.h,
 * SPMD versions included, and of other libraries. tools/bench_table.sh builds and runs it, and
 * docs/timings.md tells the method.
 *
 *   bench_table [FILTER]     the functions whose names (or whose family's) contain FILTER
 *   bench_table --domains    the domains of every family instead: `function domain set`
 *
 * One binary times either Mathri or, with -DMATHRI_BENCH_LIBS, the libraries: the system's libm, and those
 * of tools/bench_libs.sh with -DMATHRI_BENCH_CORE_MATH, _LLVM, _MUSL and _GSL (that build only needs
 * mathri.h, not the library). Mathri needs every vector width: AArch64, or x86 with AVX-512F; with
 * -DMATHRI_NO_FMA it times the FMA-free programs.
 *
 * Every function is timed on two domains (`fams`): "typical", uniform over a small range, and
 * "log-uniform", over all of the function's domain, every binade as likely as any other.
 *
 * An interval version (`_in`) stores both ends, its latency chained through lo; a function of two arguments
 * is chained through the first, a complex one through both parts.
 *
 * With -DMATHRI_BENCH_RM=FE_DOWNWARD (or FE_UPWARD, FE_TOWARDZERO) and -frounding-math it times every
 * function in that rounding mode. Each line gives, separated by tabs, the library, the family, the function,
 * the domain, then the latency and the throughput in ns, then in core cycles where the process can read its
 * own counter (macOS: proc_pid_rusage; Linux: perf_event_open, user mode only; an AArch64 Linux without a
 * PMU, such as a VM on a Mac: the time at the clock measured around it), "-" elsewhere. Each is the minimum
 * over the repetitions. The tables give the cycles: by default the repetitions are too few for the time,
 * which the clock frequency moves (more, for the time: -DMATHRI_BENCH_REPS=20). */
#ifdef __linux__
#define _GNU_SOURCE
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <complex.h>
#ifdef MATHRI_BENCH_RM
#include <fenv.h>
#endif
#define MATHRI_IMPLS 1 /* every program, under its own name (mathri_impls) */
#include "mathri.h"
#ifndef MATHRI_BENCH_LIBS
#include "mathri_special.h"
#include "mathri_complex.h"
#endif
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
/* The core cycles this process has run, or -1 where they cannot be read. */
#if defined(__APPLE__)
#include <libproc.h>
#include <unistd.h>
static void cyc_init(void){}
static double cyc(void){ struct rusage_info_v4 r;
  return proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r) ? -1 : (double)r.ri_cycles; }
#elif defined(__linux__)
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
static int cyc_fd=-1;
#if defined(__aarch64__)
/* A guest of Apple's Virtualization.framework has no PMU, and perf_event_open fails. The cycles are then
   the time integrated over the clock, which each reading measures with four chains of 2^18 dependent adds
   (one cycle each, about 60 us; the fastest, which no interrupt of the guest slowed down) and leaves out of
   the time it counts: between two readings, the time times the mean of their two clocks. The clock moves
   with the load of the host (an M4 performance core: 4.4 GHz alone, about 4.0 GHz in a long run), so one
   calibration at the start would be off by up to 10%. On an efficiency core the chain measures that core's
   clock, and the repetition reads as its (more) cycles, which the minimum over the repetitions leaves out,
   as with the counter. On the M4, with the same objects (Clang, -mcpu=apple-m1 as on macOS), the guest
   agrees with macOS within 5% for 97% of the scalar latencies, with a median within 1%; two runs in the
   guest agree within 5% for 95% of them (on macOS: within 1%). */
static int cyc_vm=0;
static double cyc_hz(void){ double best=0;
  for(int k=0;k<4;k++){ unsigned long long x=0, n=1ull<<16; double t0=now();
    for(unsigned long long i=0;i<n;i++) __asm__ volatile("add %0,%0,#1\n\tadd %0,%0,#1\n\tadd %0,%0,#1\n\tadd %0,%0,#1":"+r"(x));
    double hz=4.0*n/(now()-t0); if(hz>best) best=hz; }
  return best; }
static double cyc_vm_read(void){ static double acc=0, last=-1, hz0=0; double t=now(), hz=cyc_hz();
  if(last>=0) acc+=(t-last)*0.5*(hz0+hz);
  last=now(); hz0=hz; return acc; }
#endif
static void cyc_init(void){ struct perf_event_attr a; memset(&a,0,sizeof a); a.type=PERF_TYPE_HARDWARE; a.size=sizeof a;
  a.config=PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel=1; a.exclude_hv=1; cyc_fd=(int)syscall(SYS_perf_event_open,&a,0,-1,-1,0);
#if defined(__aarch64__)
  if(cyc_fd<0){ cyc_vm=1; cyc_vm_read(); fprintf(stderr, "bench_table: no PMU; cycles from the time at the measured clock\n"); }
#endif
}
static double cyc(void){ unsigned long long v;
#if defined(__aarch64__)
  if(cyc_vm) return cyc_vm_read();
#endif
  return cyc_fd>=0 && read(cyc_fd,&v,sizeof v)==(ssize_t)sizeof v ? (double)v : -1; }
#else
static void cyc_init(void){}
static double cyc(void){ return -1; }
#endif
static void pcyc(double c){ if(c<0) printf("\t-"); else printf("\t%.2f",c); }
/* The best of up to MATHRI_BENCH_REPS repetitions, fewer for slow functions (at least 3, or 2 s), each over
   NA inputs, shuffled before it, so that no sequence of inputs repeats: the branch predictor learns a
   repeated sequence, and a branchy function (libm's atan2, asin, ...) then times up to a third faster than
   on fresh inputs. With 3 repetitions two runs agree on the cycles within 3% for 99% of the functions. The
   cost of reading the counter (about 1,400 cycles on the M4) adds about 0.2% to the fastest functions. */
#ifndef MATHRI_BENCH_REPS
#define MATHRI_BENCH_REPS 3
#endif
#define NA (1<<18)

/* The inputs: up to four parts (the real and imaginary parts of two complex arguments), or the integers n. */
static float x32[4][NA], o32[2][NA]; static double x64[4][NA], o64[2][NA]; static int64_t xn[NA];
static int nparts, ints; /* what the function at hand uses */
static unsigned long long rng_s;
static unsigned long long rng(void){ unsigned long long z=(rng_s+=0x9e3779b97f4a7c15ull); /* splitmix64 */
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; return z^(z>>31); }
static double rng01(void){ return (double)(rng()>>11)*0x1p-53; }
static void shuffle(int bits){
  for(int i=NA-1;i>0;i--){ int j=(int)(((rng()>>32)*(unsigned long long)(i+1))>>32);
    for(int k=0;k<nparts;k++){
      if(bits==32){ float t=x32[k][i]; x32[k][i]=x32[k][j]; x32[k][j]=t; }
      else { double t=x64[k][i]; x64[k][i]=x64[k][j]; x64[k][j]=t; } }
    if(ints){ int64_t t=xn[i]; xn[i]=xn[j]; xn[j]=t; } }
}

/* ---- The domains ---- */
enum { TYPICAL, LOGU, NDOM };
static const char *const dom_names[NDOM]={"typical","log-uniform"};
#define P 0x1.921fb54442d18p0  /* pi/2 */
#define E1 0x1.78b56362cef38p-2 /* 1/e */
#define INF __builtin_inf()
/* The values of an argument: from lo to hi, without lo (OLO) or hi (OHI) themselves, 0 never; EITHER: with
   either sign. */
enum { OLO=1, OHI=2, EITHER=4 };
typedef struct { double lo, hi; int flags; } range;
/* The integers n: from -4 to 4 on the typical domain, else +-2^e, e uniform in [0, 63), rounded down. */
enum { NZ=1 /* n != 0 */, ODD=2 /* x > 0 or n odd */, YINT=4 /* x > 0 or y an integer */ };
typedef struct { const char *func; range r[NDOM][2]; const char *set[NDOM]; int fix; } fam;
#define ALL {-INF,INF,OLO|OHI}
#define POS {0,INF,OLO|OHI}
#define PI2 {-P,P,0}
#define PPI2 {0,P,OLO}
#define UNIT {-1,1,0}
#define OUNIT {-1,1,OLO|OHI}
#define GTM1 {-1,INF,OLO|OHI}
#define OPM1 {-1,P,OLO}
#define FOUR {-4,4,0}
#define ONE(f,t,l,ts,ls) {f,{{t},{l}},{ts,ls},0}
#define TWO(f,t,u,l,m,ts,ls) {f,{{t,u},{l,m}},{ts,ls},0}
/* The functions of one argument and of two that are not below have the first two. The names are the binary64
   ones. A complex function takes the range for each part of its first argument, and the second for those
   of its second. docs/timings.md says what the sets mean. */
static const fam fams[]={
  ONE("",PI2,ALL,"[-π/2, π/2]","(-∞, ∞)"),
  TWO("",PI2,PI2,ALL,ALL,"[-π/2, π/2]²","(-∞, ∞)²"),
  ONE("log",PPI2,POS,"(0, π/2]","(0, ∞)"), ONE("log2",PPI2,POS,"(0, π/2]","(0, ∞)"),
  ONE("log10",PPI2,POS,"(0, π/2]","(0, ∞)"), ONE("rsqrt",PPI2,POS,"(0, π/2]","(0, ∞)"),
  ONE("log1p",PPI2,GTM1,"(0, π/2]","(-1, ∞)"), ONE("log2p1",PPI2,GTM1,"(0, π/2]","(-1, ∞)"),
  ONE("log10p1",PPI2,GTM1,"(0, π/2]","(-1, ∞)"),
  ONE("asin",UNIT,UNIT,"[-1, 1]","[-1, 1]"), ONE("acos",UNIT,UNIT,"[-1, 1]","[-1, 1]"),
  ONE("asinpi",UNIT,UNIT,"[-1, 1]","[-1, 1]"), ONE("acospi",UNIT,UNIT,"[-1, 1]","[-1, 1]"),
  ONE("atanh",OUNIT,OUNIT,"(-1, 1)","(-1, 1)"),
#define GE1T {1,1+P,0}
#define GE1 {1,INF,OHI}
  ONE("acosh",GE1T,GE1,"[1, 1+π/2]","[1, ∞)"),
  TWO("hypot",UNIT,UNIT,ALL,ALL,"[-1, 1]²","(-∞, ∞)²"), TWO("atan2",UNIT,UNIT,ALL,ALL,"[-1, 1]²","(-∞, ∞)²"),
  TWO("atan2pi",UNIT,UNIT,ALL,ALL,"[-1, 1]²","(-∞, ∞)²"),
  {"pow",{{PPI2,FOUR},{ALL,ALL}},{"(0, π/2] × [-4, 4]","(-∞, ∞)², x > 0 or y ∈ ℤ"},YINT},
  TWO("powr",PPI2,FOUR,POS,ALL,"(0, π/2] × [-4, 4]","(0, ∞) × (-∞, ∞)"),
  ONE("pown",PPI2,ALL,"(0, π/2] × {-4, …, 4}","(-∞, ∞) × ±[1, 2⁶³)"),
  ONE("compoundn",PPI2,GTM1,"(0, π/2] × {-4, …, 4}","(-1, ∞) × ±[1, 2⁶³)"),
  {"rootn",{{PPI2},{ALL}},{"(0, π/2] × ±{1, 2, 3, 4}","(-∞, ∞) × ±[1, 2⁶³), x > 0 or n odd"},NZ|ODD},
  /* the special functions */
  ONE("asind",UNIT,UNIT,"[-1, 1]","[-1, 1]"), ONE("acosd",UNIT,UNIT,"[-1, 1]","[-1, 1]"),
#define DEG {-90,90,0}
  ONE("sind",DEG,ALL,"[-90, 90]","(-∞, ∞)"), ONE("cosd",DEG,ALL,"[-90, 90]","(-∞, ∞)"),
  ONE("tand",DEG,ALL,"[-90, 90]","(-∞, ∞)"),
#define AGE1T {1,1+P,EITHER}
#define AGE1 {1,INF,OHI|EITHER}
#define AGT1T {1,1+P,OLO|EITHER}
#define AGT1 {1,INF,OLO|OHI|EITHER}
  ONE("acsc",AGE1T,AGE1,"±[1, 1+π/2]","±[1, ∞)"), ONE("asec",AGE1T,AGE1,"±[1, 1+π/2]","±[1, ∞)"),
  ONE("acoth",AGT1T,AGT1,"±(1, 1+π/2]","±(1, ∞)"),
#define U01 {0,1,OLO}
#define O01 {0,1,OLO|OHI}
#define O02 {0,2,OLO|OHI}
  ONE("asech",U01,U01,"(0, 1]","(0, 1]"),
  ONE("erfinv",OUNIT,OUNIT,"(-1, 1)","(-1, 1)"), ONE("erfcinv",O02,O02,"(0, 2)","(0, 2)"),
  ONE("ndtri",O01,O01,"(0, 1)","(0, 1)"), ONE("logit",O01,O01,"(0, 1)","(0, 1)"),
  ONE("comp_ellint_1",OUNIT,OUNIT,"(-1, 1)","(-1, 1)"), ONE("comp_ellint_2",OUNIT,OUNIT,"(-1, 1)","(-1, 1)"),
  ONE("entr",PPI2,POS,"(0, π/2]","(0, ∞)"), ONE("expint_e1",PPI2,POS,"(0, π/2]","(0, ∞)"),
  ONE("trigamma",PPI2,POS,"(0, π/2]","(0, ∞)"),
  ONE("sqrt1pm1",OPM1,GTM1,"(-1, π/2]","(-1, ∞)"), ONE("log1pmx",OPM1,GTM1,"(-1, π/2]","(-1, ∞)"),
#define NPI2 {-P,0,OHI}
#define NEG {-INF,0,OLO|OHI}
  ONE("log1mexp",NPI2,NEG,"[-π/2, 0)","(-∞, 0)"),
#define W0T {-E1,P,0}
#define W0 {-E1,INF,OHI}
#define WM1 {-E1,0,OHI}
  ONE("lambertw0",W0T,W0,"[-1/e, π/2]","[-1/e, ∞)"), ONE("lambertwm1",WM1,WM1,"[-1/e, 0)","[-1/e, 0)"),
#define OPI2 {-P,P,OLO|OHI}
  ONE("invgd",OPI2,OPI2,"(-π/2, π/2)","(-π/2, π/2)"),
  TWO("agm",PPI2,PPI2,POS,POS,"(0, π/2]²","(0, ∞)²"), TWO("beta",PPI2,PPI2,POS,POS,"(0, π/2]²","(0, ∞)²"),
  TWO("xlogy",PI2,PPI2,ALL,POS,"[-π/2, π/2] × (0, π/2]","(-∞, ∞) × (0, ∞)"),
  TWO("xlog1py",PI2,OPM1,ALL,GTM1,"[-π/2, π/2] × (-1, π/2]","(-∞, ∞) × (-1, ∞)"),
};
/* The complex functions: the sets are those of the real and of the imaginary parts. */
#define CONE(f) ONE(f,UNIT,ALL,"Re z, Im z ∈ [-1, 1]","Re z, Im z ∈ (-∞, ∞)")
#define CPOW(f) TWO(f,PI2,FOUR,ALL,ALL,"Re z, Im z ∈ [-π/2, π/2]; Re w, Im w ∈ [-4, 4]","Re z, Im z, Re w, Im w ∈ (-∞, ∞)")
#define CPOWN(f) ONE(f,PI2,ALL,"Re z, Im z ∈ [-π/2, π/2]; n ∈ {-4, …, 4}","Re z, Im z ∈ (-∞, ∞); n ∈ ±[1, 2⁶³)")
static const fam cfams[]={
  ONE("",PI2,ALL,"Re z, Im z ∈ [-π/2, π/2]","Re z, Im z ∈ (-∞, ∞)"),
  CPOW(""),
  CONE("casin"), CONE("cacos"), CONE("casinpi"), CONE("cacospi"), CONE("catanh"),
  CPOWN("cpown"), CPOWN("ccompoundn"),
  {"crootn",{{PI2},{ALL}},{"Re z, Im z ∈ [-π/2, π/2]; n ∈ ±{1, 2, 3, 4}","Re z, Im z ∈ (-∞, ∞); n ∈ ±[1, 2⁶³)"},NZ},
};
#define LEN(a) (sizeof(a)/sizeof((a)[0]))

/* One value of a range, in the format. Log-uniform: uniform over the floating-point numbers of the range,
   so every binade is as likely as any other, the subnormals together as one. */
static double lift32(double v, int up){ float f=(float)v; /* v, or the next binary32 into the range */
  if(up ? (double)f<v : (double)f>v) f=nextafterf(f,up?INFINITY:-INFINITY);
  return f; }
static int64_t ord(double v, int bits){ int64_t m;
  if(bits==32){ float f=(float)fabs(v); int32_t i; memcpy(&i,&f,4); m=i; } else { double d=fabs(v); memcpy(&m,&d,8); }
  return v<0 ? -m : m; }
static double unord(int64_t k, int bits){ int64_t m=k<0?-k:k; double d;
  if(bits==32){ int32_t i=(int32_t)m; float f; memcpy(&f,&i,4); d=f; } else memcpy(&d,&m,8);
  return k<0 ? -d : d; }
static double draw(range r, int dom, int bits){ double v;
  if(bits==32){ r.lo=lift32(r.lo,1); r.hi=lift32(r.hi,0); }
  if(dom==TYPICAL) do{ v=r.lo+rng01()*(r.hi-r.lo); if(bits==32) v=(float)v; }
    while(v==0 || v<r.lo || v>r.hi || (v==r.lo && r.flags&OLO) || (v==r.hi && r.flags&OHI));
  else { int64_t a=ord(r.lo,bits)+!!(r.flags&OLO), b=ord(r.hi,bits)-!!(r.flags&OHI), k;
    unsigned long long n=(unsigned long long)b-(unsigned long long)a+1;
    do k=(int64_t)((unsigned long long)a+rng()%n); while(k==0);
    v=unord(k,bits); }
  return r.flags&EITHER && rng()>>63 ? -v : v; }

/* ---- The functions ---- */
enum { REAL, INTERVAL, COMPLEX };
typedef struct { const char *lib, *func, *name; int bits, lanes, args, kind; double max_abs; mathri_fnptr fn; } prog;
static const fam *family(const prog *p){
  const fam *t=p->kind==COMPLEX?cfams:fams; size_t n=p->kind==COMPLEX?LEN(cfams):LEN(fams), l=strlen(p->func);
  if(p->bits==32) l--; /* the f */
  for(size_t i=2;i<n;i++) if(strlen(t[i].func)==l && !strncmp(t[i].func,p->func,l)) return &t[i];
  return &t[p->args==2]; }
static void inputs(const prog *p, int dom){
  const fam *m=family(p); const range *r=m->r[dom];
  int parts=p->kind==COMPLEX?2:1; rng_s=1;
  ints=p->args==3; nparts=parts*(p->args==2?2:1);
  for(int i=0;i<NA;i++){ double v[4]; int64_t n=0;
    for(int k=0;k<nparts;k++) v[k]=draw(r[k/parts],dom,p->bits);
    if(ints){ do n=dom==TYPICAL ? (int64_t)(rng()%9)-4 : (int64_t)exp2(63*rng01())*(rng()>>63?-1:1); while(n==0 && m->fix&NZ); }
    if((m->fix&YINT && v[1]!=rint(v[1])) || (m->fix&ODD && !(n&1))) v[0]=fabs(v[0]);
    for(int k=0;k<nparts;k++){ if(p->bits==32) x32[k][i]=(float)v[k]; else x64[k][i]=v[k]; }
    xn[i]=n; }
}
volatile double sink;
/* The rounding mode of the timing, set only around it: the inputs are made in round-to-nearest, the same in
   every mode. */
#ifdef MATHRI_BENCH_RM
static void rm_on(void){ if(fesetround(MATHRI_BENCH_RM)){ fprintf(stderr, "fesetround failed\n"); exit(1); } }
static void rm_off(void){ fesetround(FE_TONEAREST); }
#else
static void rm_on(void){}
static void rm_off(void){}
#endif
#define LOOP(L, body, lbody) do{ double best=1e9, lat=1e9, cbest=1e30, clat=1e30, t00=now(); rm_on(); \
  for(int rep=0;rep<MATHRI_BENCH_REPS && (rep<3 || now()-t00<2.0);rep++){ shuffle(p->bits); \
    double c0=cyc(), t0=now(); for(int i=0;i<NA;i+=L){ body; } double t=(now()-t0)/NA, c=(cyc()-c0)/NA; if(t<best)best=t; if(c<cbest)cbest=c; \
    c0=cyc(); t0=now(); for(int i=0;i<NA;i+=L){ lbody; } t=(now()-t0)/NA*L; c=(cyc()-c0)/NA*L; if(t<lat)lat=t; if(c<clat)clat=c; } \
  rm_off(); \
  double a=0; for(int i=0;i<NA;i++) a+=p->bits==32?o32[0][i]+o32[1][i]:o64[0][i]+o64[1][i]; sink=a; \
  printf("%s\t%s\t%s",p->lib,p->func,p->name); if(p->lanes>1) printf("_x%d",p->lanes); \
  printf("\t%s\t%.3f\t%.3f",dom_names[dom],lat*1e9,best*1e9); \
  if(cyc()<0){ cbest=clat=-1; } pcyc(clat); pcyc(cbest); printf("\n"); fflush(stdout); }while(0)
/* The dependence of an input on the previous result y: x + (y & 0), the zero unknown to the compiler. It
   costs an `and` and an addition, and leaves x as it is whatever y is, infinities and NaN included. */
#define DEP(VT,y,m) ((VT)((__typeof__(m))(y) & (m)))
typedef float v4f __attribute__((vector_size(16))); typedef double v2d __attribute__((vector_size(16)));
typedef __typeof__((v4f){0}==(v4f){0}) m4f; typedef __typeof__((v2d){0}==(v2d){0}) m2d;
#define ZERO(MT,m) MT m={0}; __asm__("":"+m"(m))
static inline __attribute__((always_inline)) float dep32(float y, m4f m){ v4f v; v[0]=y; return DEP(v4f,v,m)[0]; }
static inline __attribute__((always_inline)) double dep64(double y, m2d m){ v2d v; v[0]=y; return DEP(v2d,v,m)[0]; }
#define LD(VT,a) (*(const VT*)memcpy(&(VT){0},(a)+i,sizeof(VT)))
#define A1(X,VT,IT)
#define A2(X,VT,IT) , LD(VT,X[1])
#define A3(X,VT,IT) , LD(IT,xn)
/* The type of the function: result R, an argument VT, and none, another VT or an IT. */
#define F1(R,VT,IT) R (*f)(VT)=(R (*)(VT))p->fn
#define F2(R,VT,IT) R (*f)(VT,VT)=(R (*)(VT,VT))p->fn
#define F3(R,VT,IT) R (*f)(VT,IT)=(R (*)(VT,IT))p->fn
#define SCALAR(B,T,MT,n) { ZERO(MT,m); T y=0; \
  if(p->kind==REAL){ F##n(T,T,int64_t); LOOP(1, o##B[0][i]=f(x##B[0][i] A##n(x##B,T,int64_t)), \
    y=f(x##B[0][i]+dep##B(y,m) A##n(x##B,T,int64_t))); } \
  else { F##n(mathri_f##B##_in,T,int64_t); LOOP(1, mathri_f##B##_in r=f(x##B[0][i] A##n(x##B,T,int64_t)); o##B[0][i]=r.lo; o##B[1][i]=r.hi, \
    y=f(x##B[0][i]+dep##B(y,m) A##n(x##B,T,int64_t)).lo); } \
  sink+=y; }
#define VECTOR(B,L,n) { typedef mathri_f##B##x##L VT; typedef mathri_i64x##L IT; typedef __typeof__((VT){0}==(VT){0}) MT; \
  ZERO(MT,m); VT y={0}; \
  if(p->kind==REAL){ F##n(VT,VT,IT); LOOP(L, VT v=f(LD(VT,x##B[0]) A##n(x##B,VT,IT)); memcpy(o##B[0]+i,&v,sizeof v), \
    y=f(LD(VT,x##B[0])+DEP(VT,y,m) A##n(x##B,VT,IT))); } \
  else { F##n(mathri_f##B##x##L##_in,VT,IT); LOOP(L, mathri_f##B##x##L##_in r=f(LD(VT,x##B[0]) A##n(x##B,VT,IT)); \
      memcpy(o##B[0]+i,&r.lo,sizeof r.lo); memcpy(o##B[1]+i,&r.hi,sizeof r.hi), \
    y=f(LD(VT,x##B[0])+DEP(VT,y,m) A##n(x##B,VT,IT)).lo); } \
  sink+=y[0]; }
/* A complex value has the layout of an array of its two parts. */
#define CX(T,a,b) (((union { T p[2]; T _Complex z; }){{(a),(b)}}).z)
#define C1(X,T)
#define C2(X,T) , CX(T,X[2][i],X[3][i])
#define C3(X,T) , xn[i]
#define CSCALAR(B,T,MT,n) { ZERO(MT,m); T _Complex y=0; F##n(T _Complex,T _Complex,int64_t); \
  LOOP(1, T _Complex r=f(CX(T,x##B[0][i],x##B[1][i]) C##n(x##B,T)); o##B[0][i]=__real__ r; o##B[1][i]=__imag__ r, \
    y=f(CX(T,x##B[0][i]+dep##B(__real__ y,m),x##B[1][i]+dep##B(__imag__ y,m)) C##n(x##B,T))); \
  sink+=__real__ y+__imag__ y; }
#define RUN(n) do{ \
  if(p->kind==COMPLEX){ if(p->bits==32) CSCALAR(32,float,m4f,n) else CSCALAR(64,double,m2d,n) } \
  else if(p->bits==32) switch(p->lanes){ \
    case 1: SCALAR(32,float,m4f,n) break; case 4: VECTOR(32,4,n) break; \
    case 8: VECTOR(32,8,n) break; case 16: VECTOR(32,16,n) break; } \
  else switch(p->lanes){ \
    case 1: SCALAR(64,double,m2d,n) break; case 2: VECTOR(64,2,n) break; \
    case 4: VECTOR(64,4,n) break; case 8: VECTOR(64,8,n) break; } }while(0)
static void run1(const prog *p, int dom){ RUN(1); }
static void run2(const prog *p, int dom){ RUN(2); }
static void run3(const prog *p, int dom){ RUN(3); }

/* ---- What is timed ---- */
#ifdef MATHRI_BENCH_LIBS
/* The libraries' functions. The prototypes are written here, as the libraries' headers would clash. */
#define FN(lib,func,name,bits,args,kind) {lib,#func,#name,bits,1,args,kind,0,(mathri_fnptr)name},
#define R1(lib,p,n) FN(lib,n##f,p##n##f,32,1,REAL) FN(lib,n,p##n,64,1,REAL)
#define R2(lib,p,n) FN(lib,n##f,p##n##f,32,2,REAL) FN(lib,n,p##n,64,2,REAL)
#define Z1(lib,p,n) FN(lib,n##f,p##n##f,32,1,COMPLEX) FN(lib,n,p##n,64,1,COMPLEX)
#define Z2(lib,p,n) FN(lib,n##f,p##n##f,32,2,COMPLEX) FN(lib,n,p##n,64,2,COMPLEX)
#define DR1(lib,p,n) float p##n##f(float); double p##n(double);
#define DR2(lib,p,n) float p##n##f(float,float); double p##n(double,double);
#define DZ1(lib,p,n) float _Complex p##n##f(float _Complex); double _Complex p##n(double _Complex);
#define DZ2(lib,p,n) float _Complex p##n##f(float _Complex,float _Complex); double _Complex p##n(double _Complex,double _Complex);
/* the functions of C99, and its complex ones, that both the system's libm and musl have */
#define C99(X1,X2,Y1,Y2,l,p) X1(l,p,sin) X1(l,p,cos) X1(l,p,tan) X1(l,p,asin) X1(l,p,acos) X1(l,p,atan) X1(l,p,sinh) X1(l,p,cosh) \
  X1(l,p,tanh) X1(l,p,asinh) X1(l,p,acosh) X1(l,p,atanh) X1(l,p,exp) X1(l,p,exp2) X1(l,p,expm1) X1(l,p,log) X1(l,p,log2) \
  X1(l,p,log10) X1(l,p,log1p) X1(l,p,cbrt) X1(l,p,erf) X1(l,p,erfc) X1(l,p,tgamma) X1(l,p,lgamma) \
  X2(l,p,hypot) X2(l,p,atan2) X2(l,p,pow) \
  Y1(l,p,cexp) Y1(l,p,clog) Y1(l,p,csqrt) Y1(l,p,csin) Y1(l,p,ccos) Y1(l,p,ctan) Y1(l,p,csinh) Y1(l,p,ccosh) Y1(l,p,ctanh) \
  Y1(l,p,casin) Y1(l,p,cacos) Y1(l,p,catan) Y1(l,p,casinh) Y1(l,p,cacosh) Y1(l,p,catanh) Y2(l,p,cpow)
#ifdef MATHRI_BENCH_MUSL
C99(DR1,DR2,DZ1,DZ2,,musl_) DR1(,musl_,exp10)
#endif
#ifdef MATHRI_BENCH_CORE_MATH
#define CM(X1,X2) X1("core-math",cr_,sin) X1("core-math",cr_,cos) X1("core-math",cr_,tan) X1("core-math",cr_,asin) X1("core-math",cr_,acos) \
  X1("core-math",cr_,atan) X1("core-math",cr_,sinh) X1("core-math",cr_,cosh) X1("core-math",cr_,tanh) X1("core-math",cr_,asinh) \
  X1("core-math",cr_,acosh) X1("core-math",cr_,atanh) X1("core-math",cr_,sinpi) X1("core-math",cr_,cospi) X1("core-math",cr_,tanpi) \
  X1("core-math",cr_,asinpi) X1("core-math",cr_,acospi) X1("core-math",cr_,atanpi) X1("core-math",cr_,exp) X1("core-math",cr_,exp2) \
  X1("core-math",cr_,exp10) X1("core-math",cr_,expm1) X1("core-math",cr_,exp2m1) X1("core-math",cr_,exp10m1) X1("core-math",cr_,log) \
  X1("core-math",cr_,log2) X1("core-math",cr_,log10) X1("core-math",cr_,log1p) X1("core-math",cr_,log2p1) X1("core-math",cr_,log10p1) \
  X1("core-math",cr_,cbrt) X1("core-math",cr_,rsqrt) X1("core-math",cr_,erf) X1("core-math",cr_,erfc) X1("core-math",cr_,tgamma) \
  X1("core-math",cr_,lgamma) X2("core-math",cr_,hypot) X2("core-math",cr_,atan2) X2("core-math",cr_,atan2pi) X2("core-math",cr_,pow)
CM(DR1,DR2)
#endif
#ifdef MATHRI_BENCH_LLVM /* tools/bench_libs.sh has the same list */
#define L32(X) X(acos) X(acosh) X(acospi) X(asin) X(asinh) X(asinpi) X(atan) X(atanh) X(cbrt) X(cos) X(cosh) X(cospi) X(erf) \
  X(exp) X(exp10) X(exp10m1) X(exp2) X(exp2m1) X(expm1) X(log) X(log10) X(log1p) X(log2) X(rsqrt) X(sin) X(sinh) X(sinpi) X(tan) \
  X(tanh) X(tanpi)
#define L64(X) X(acos) X(asin) X(asinpi) X(atan) X(cbrt) X(cos) X(exp) X(exp10) X(exp2) X(expm1) X(log) X(log10) X(log1p) X(log2) \
  X(sin) X(tan)
#define D32(n) float llvm_##n##f(float);
#define D64(n) double llvm_##n(double);
L32(D32) L64(D64) DR2(,llvm_,atan2) DR2(,llvm_,hypot) DR2(,llvm_,pow)
#define T32(n) FN("llvm-libc",n##f,llvm_##n##f,32,1,REAL)
#define T64(n) FN("llvm-libc",n,llvm_##n,64,1,REAL)
#endif
#ifdef MATHRI_BENCH_GSL
/* GSL has binary64 functions only. A special function in binary32, which no other library here has, is the
   binary64 one rounded to binary32. gsl_complex has the layout of double _Complex, and is passed like it. */
typedef void gsl_handler(const char*,const char*,int,int); gsl_handler *gsl_set_error_handler_off(void);
#define GSL_ISO(X) X(sin,gsl_sf_sin) X(cos,gsl_sf_cos) X(sinpi,gsl_sf_sin_pi) X(cospi,gsl_sf_cos_pi) X(exp,gsl_sf_exp) X(exp2,gsl_sf_exp2) \
  X(expm1,gsl_sf_expm1) X(log,gsl_sf_log) X(log1p,gsl_sf_log1p) X(asinh,gsl_asinh) X(acosh,gsl_acosh) X(atanh,gsl_atanh) \
  X(erf,gsl_sf_erf) X(erfc,gsl_sf_erfc) X(tgamma,gsl_sf_gamma) X(lgamma,gsl_sf_lngamma)
#define GSL_SPECIAL(X) X(dawson,gsl_sf_dawson) X(erfcx,gsl_sf_erfcx) X(exprel,gsl_sf_exprel) X(log1pexp,gsl_sf_fermi_dirac_0) \
  X(ndtr,gsl_cdf_ugaussian_P) X(ndtri,gsl_cdf_ugaussian_Pinv) X(npdf,gsl_sf_erf_Z) X(rgamma,gsl_sf_gammainv) X(sincpi,gsl_sf_sinc) \
  X(comp_ellint_1,gsl_sf_ellint_Kcomp) X(comp_ellint_2,gsl_sf_ellint_Ecomp)
#define GSL_SPECIAL32(X) X(dilog,gsl_sf_dilog) X(expint,gsl_sf_expint_Ei) X(expint_e1,gsl_sf_expint_E1) X(i0,gsl_sf_bessel_I0) \
  X(i1,gsl_sf_bessel_I1) X(lambertw0,gsl_sf_lambert_W0) X(lambertwm1,gsl_sf_lambert_Wm1) X(log1pmx,gsl_sf_log1pmx) \
  X(logcosh,gsl_sf_lncosh) X(shi,gsl_sf_Shi) X(trigamma,gsl_sf_psi_1)
#define GSL_COMPLEX(X) X(cexp,gsl_complex_exp) X(clog,gsl_complex_log) X(clog10,gsl_complex_log10) X(csqrt,gsl_complex_sqrt) \
  X(csin,gsl_complex_sin) X(ccos,gsl_complex_cos) X(ctan,gsl_complex_tan) X(csinh,gsl_complex_sinh) X(ccosh,gsl_complex_cosh) \
  X(ctanh,gsl_complex_tanh) X(casin,gsl_complex_arcsin) X(cacos,gsl_complex_arccos) X(catan,gsl_complex_arctan) \
  X(casinh,gsl_complex_arcsinh) X(cacosh,gsl_complex_arccosh) X(catanh,gsl_complex_arctanh)
double gsl_sf_ellint_Kcomp(double,unsigned), gsl_sf_ellint_Ecomp(double,unsigned);
static double ellint_K(double k){ return gsl_sf_ellint_Kcomp(k,0); } /* GSL_PREC_DOUBLE */
static double ellint_E(double k){ return gsl_sf_ellint_Ecomp(k,0); }
#define gsl_sf_ellint_Kcomp ellint_K
#define gsl_sf_ellint_Ecomp ellint_E
#define GD(f,g) double g(double);
#define GD32(f,g) static float g##_32(float x){ return (float)g(x); }
#define GDZ(f,g) double _Complex g(double _Complex);
#define G64(f,g) {"gsl",#f,GNAME(g),64,1,1,REAL,0,(mathri_fnptr)g},
#define G32(f,g) {"gsl",#f "f",GNAME(g),32,1,1,REAL,0,(mathri_fnptr)g##_32},
#define GZ(f,g) {"gsl",#f,#g,64,1,1,COMPLEX,0,(mathri_fnptr)g},
#define GNAME(g) #g
GSL_ISO(GD)
double gsl_sf_dawson(double), gsl_sf_erfcx(double), gsl_sf_exprel(double), gsl_sf_fermi_dirac_0(double), gsl_cdf_ugaussian_P(double),
  gsl_cdf_ugaussian_Pinv(double), gsl_sf_erf_Z(double), gsl_sf_gammainv(double), gsl_sf_sinc(double);
GSL_SPECIAL32(GD) GSL_SPECIAL(GD32) GSL_SPECIAL32(GD32) GSL_COMPLEX(GDZ)
double gsl_sf_hypot(double,double), gsl_pow_int(double,int), gsl_sf_beta(double,double);
double _Complex gsl_complex_pow(double _Complex,double _Complex);
static double pow_int(double x, int64_t n){ return gsl_pow_int(x,(int)n); }
static float beta_32(float x, float y){ return (float)gsl_sf_beta(x,y); }
#endif
static const prog libs[]={
#if defined(__APPLE__)
#define SYS "apple"
#elif defined(__GLIBC__)
#define SYS "glibc"
#endif
#ifdef SYS
  C99(R1,R2,Z1,Z2,SYS,)
#endif
#ifdef __APPLE__ /* reserved names, but in <math.h> */
#define AP(n) FN(SYS,n##f,__##n##f,32,1,REAL) FN(SYS,n,__##n,64,1,REAL)
  AP(sinpi) AP(cospi) AP(tanpi) AP(exp10)
#elif defined(__GLIBC__)
  R1(SYS,,exp10) Z1(SYS,,clog10)
#if __GLIBC__ > 2 || __GLIBC_MINOR__ >= 40
  R1(SYS,,exp2m1) R1(SYS,,exp10m1) R1(SYS,,log2p1) R1(SYS,,log10p1)
#endif
#endif
#ifdef MATHRI_BENCH_CORE_MATH
  CM(R1,R2)
#endif
#ifdef MATHRI_BENCH_LLVM
  L32(T32) L64(T64) R2("llvm-libc",llvm_,atan2) R2("llvm-libc",llvm_,hypot) R2("llvm-libc",llvm_,pow)
#endif
#ifdef MATHRI_BENCH_MUSL
  C99(R1,R2,Z1,Z2,"musl",musl_) R1("musl",musl_,exp10)
#endif
#ifdef MATHRI_BENCH_GSL
  GSL_ISO(G64) GSL_SPECIAL(G64) GSL_SPECIAL(G32) GSL_SPECIAL32(G32) GSL_COMPLEX(GZ)
  {"gsl","hypot","gsl_sf_hypot",64,1,2,REAL,0,(mathri_fnptr)gsl_sf_hypot},
  {"gsl","betaf","gsl_sf_beta",32,1,2,REAL,0,(mathri_fnptr)beta_32},
  {"gsl","pown","gsl_pow_int",64,1,3,REAL,-1,(mathri_fnptr)pow_int}, /* n an int: the typical domain only */
  {"gsl","cpow","gsl_complex_pow",64,1,2,COMPLEX,0,(mathri_fnptr)gsl_complex_pow},
#endif
};
#else
/* tools/bench_table.sh writes complex_impls.h from mathri_complex.h, which has no table: the most accurate
   name of each function, X(bits, function, accuracy, args), args as in mathri_impl. */
static const prog complex_impls[]={
#define X(bits,f,a,args) {"mathri",#f,"mathri_" #f "_" #a,bits,1,args,COMPLEX,0,(mathri_fnptr)mathri_##f##_##a},
#include "complex_impls.h"
#undef X
};
#endif

static prog *progs; static size_t nprogs;
static void add(prog p){ static size_t cap; if(nprogs==cap){ cap=cap?2*cap:4096; progs=realloc(progs,cap*sizeof *progs); if(!progs) exit(1); }
  progs[nprogs++]=p; }
#ifndef MATHRI_BENCH_LIBS
static void add_impls(const mathri_impl *t, unsigned n){
  for(unsigned k=0;k<n;k++) add((prog){"mathri",t[k].func,t[k].name,t[k].bits,t[k].lanes,t[k].args,t[k].acc==-2?INTERVAL:REAL,t[k].max_abs,t[k].fn}); }
#endif
int main(int argc, char **argv){
  const char *filt=argc>1?argv[1]:"";
#ifdef MATHRI_BENCH_LIBS
  for(size_t k=0;k<LEN(libs);k++) add(libs[k]);
#ifdef MATHRI_BENCH_GSL
  gsl_set_error_handler_off();
#endif
#else
  add_impls(mathri_impls,mathri_nimpls); add_impls(mathri_special_impls,mathri_special_nimpls);
  for(size_t k=0;k<LEN(complex_impls);k++) add(complex_impls[k]);
#endif
  int domains=!strcmp(filt,"--domains"); if(!domains) cyc_init();
  /* the programs of one function together, on the same inputs */
  char *done=calloc(nprogs,1); if(!done) exit(1);
  for(size_t k=0;k<nprogs;k++){ if(done[k]) continue;
    const prog *q=&progs[k];
    if(domains) for(int d=0;d<NDOM;d++) printf("%s\t%s\t%s\n",q->func,dom_names[d],family(q)->set[d]);
    for(int d=0;d<NDOM;d++){ int have=0;
      for(size_t j=k;j<nprogs;j++){ const prog *p=&progs[j];
        if(strcmp(p->func,q->func)) continue;
        done[j]=1;
        if(domains || !(strstr(p->name,filt) || strstr(p->func,filt))) continue;
        if(d==LOGU && p->max_abs!=0) continue; /* nothing is promised on all of the domain */
        if(!have){ inputs(p,d); have=1; }
        if(p->args==1) run1(p,d); else if(p->args==2) run2(p,d); else run3(p,d); } } }
  return 0;
}
