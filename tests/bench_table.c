/* The tables of README.md and docs/: latency (per call, each input depending on the previous
 * result) and throughput (per element) of every scalar and SPMD function and of the system libm,
 * on |x| <= pi/2 (log2, log and rsqrt: on |x|; asin, acos and atanh: on |x| <= 1; acosh: on
 * 1 + |x|; hypotf, hypot, atan2f and atan2: on |x|, |y| <= 1, the powers: on 0 < x <= pi/2,
 * |y| <= 4, pown on the integers |n| <= 4, the latency chained through the first argument). Needs
 * every vector width: AArch64, or x86 with AVX-512F. With -DMATHRI_NO_FMA it times the FMA-free programs,
 * leaving out the functions that need FMA. An argument times only the functions whose names contain
 * it (e.g. `bench_table hypot`). An interval version (`_in`) stores both ends, its latency chained
 * through lo. With -DMATHRI_BENCH_RM=FE_DOWNWARD (or FE_UPWARD, FE_TOWARDZERO) and -frounding-math it
 * times every function in that rounding mode. Each line gives the latency and the throughput in ns, then in
 * core cycles where the process can read its own counter (macOS: proc_pid_rusage; Linux: perf_event_open,
 * user mode only; an AArch64 Linux without a PMU, such as a VM on a Mac: the time at the clock measured around it),
 * "-" elsewhere. Each is the minimum over the repetitions. The tables give the cycles: by
 * default the repetitions are too few for the time, which the clock frequency moves (more, for the time:
 * -DMATHRI_BENCH_REPS=20 -DMATHRI_BENCH_PASSES=20 -DMATHRI_BENCH_SHUFFLE=0). */
#ifdef __linux__
#define _GNU_SOURCE
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#ifdef MATHRI_BENCH_RM
#include <fenv.h>
#endif
#define MATHRI_IMPLS 1 /* every program, under its own name (mathri_impls) */
#include "mathri.h"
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
static void pcyc(double c){ if(c<0) printf(" %8s","-"); else printf(" %8.2f",c); }
/* The best of up to MATHRI_BENCH_REPS repetitions, fewer for slow functions (at least 3, or 2 s), each of
   MATHRI_BENCH_PASSES passes over the N inputs. With MATHRI_BENCH_SHUFFLE (the default) the passes run over
   as many shuffled copies of the inputs (NA of them), shuffled again before each repetition, so that no
   sequence of inputs repeats: the branch predictor learns a repeated sequence, and a branchy function
   (libm's atan2, asin, ...) then times up to a third faster than on fresh inputs. With 3 repetitions of 4
   passes two runs agree on the cycles within 3% for 99% of the functions. The cost of reading the counter
   (about 1,400 cycles on the M4) adds about 0.2% to the fastest functions. */
#ifndef MATHRI_BENCH_REPS
#define MATHRI_BENCH_REPS 3
#endif
#ifndef MATHRI_BENCH_PASSES
#define MATHRI_BENCH_PASSES 4
#endif
#ifndef MATHRI_BENCH_SHUFFLE
#define MATHRI_BENCH_SHUFFLE 1
#endif
#define PS MATHRI_BENCH_PASSES
#define N (1<<16)
#if MATHRI_BENCH_SHUFFLE
#define NA (MATHRI_BENCH_PASSES*N)
#define PL 1
#else
#define NA N
#define PL MATHRI_BENCH_PASSES
#endif
static float fi[NA], fj[NA], fo[NA], fp[NA]; static double di[NA], dj[NA], dO[NA], dp[NA]; static int64_t nj[NA];
static void shuffle(void){
#if MATHRI_BENCH_SHUFFLE
  static unsigned long long s=0x9e3779b97f4a7c15ull;
  for(int i=NA-1;i>0;i--){ s^=s<<13; s^=s>>7; s^=s<<17; int j=(int)(s%(unsigned long long)(i+1));
    float f=fi[i]; fi[i]=fi[j]; fi[j]=f; f=fj[i]; fj[i]=fj[j]; fj[j]=f;
    double d=di[i]; di[i]=di[j]; di[j]=d; d=dj[i]; dj[i]=dj[j]; dj[j]=d; int64_t n=nj[i]; nj[i]=nj[j]; nj[j]=n; }
#endif
}
volatile double sink;
/* The rounding mode of the timing, set only around it: the inputs are made in round-to-nearest, the same in
   every mode (rounded upward, 2*rand()/RAND_MAX - 1 can exceed 1, and asinf's latency chain becomes NaN). */
#ifdef MATHRI_BENCH_RM
static void rm_on(void){ if(fesetround(MATHRI_BENCH_RM)){ fprintf(stderr, "fesetround failed\n"); exit(1); } }
static void rm_off(void){ fesetround(FE_TONEAREST); }
#else
static void rm_on(void){}
static void rm_off(void){}
#endif
/* With -DMATHRI_BENCH_CORE_MATH, linked with CORE-MATH's functions (tools/bench_table.sh, CORE_MATH=DIR):
   their cr_<f>, both formats, in the rows of the libm of each class of inputs. */
#ifdef MATHRI_BENCH_CORE_MATH
#define X1(n) float cr_##n##f(float); double cr_##n(double);
#define X2(n) float cr_##n##f(float,float); double cr_##n(double,double);
X1(sin) X1(cos) X1(tan) X1(exp2) X1(exp) X1(atan) X1(sinh) X1(cosh) X1(tanh) X1(asinh) X1(expm1) X1(erf) X1(erfc) X1(cbrt) X1(tgamma) X1(lgamma) X1(exp10) X1(exp2m1) X1(exp10m1) X1(sinpi) X1(cospi) X1(tanpi) X1(atanpi) X1(log2) X1(log) X1(log10) X1(log1p) X1(log2p1) X1(log10p1) X1(rsqrt) X1(asin) X1(acos) X1(atanh) X1(asinpi) X1(acospi) X1(acosh)
X2(hypot) X2(atan2) X2(atan2pi) X2(pow)
#undef X1
#undef X2
#define CM(...) __VA_ARGS__
#else
#define CM(...)
#endif
static const char *filt;
static int skip(const char *name){ return filt && !strstr(name, filt); }
#define LOOP(T, in, out, body, lbody, L) do{ double best=1e9, lat=1e9, cbest=1e30, clat=1e30, t00=now(); rm_on(); for(int rep=0;rep<MATHRI_BENCH_REPS && (rep<3 || now()-t00<2.0);rep++){ shuffle(); \
  double c0=cyc(), t0=now(); for(int r=0;r<PL;r++) for(int i=0;i<NA;i+=L){ body; } double t=(now()-t0)/((double)PS*N), c=(cyc()-c0)/((double)PS*N); if(t<best)best=t; if(c<cbest)cbest=c; \
  c0=cyc(); t0=now(); for(int r=0;r<PL;r++) for(int i=0;i<NA;i+=L){ lbody; } t=(now()-t0)/((double)PS*N)*L; c=(cyc()-c0)/((double)PS*N)*L; if(t<lat)lat=t; if(c<clat)clat=c;} rm_off(); \
  double a=0; for(int i=0;i<N;i++) a+=out[i]; sink=a; printf("%-28s %8.3f %8.3f", name, lat*1e9, best*1e9); \
  if(cyc()<0){ cbest=clat=-1; } pcyc(clat); pcyc(cbest); printf("\n"); fflush(stdout);}while(0)
#define S32N(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, fo[i]=f(fi[i]), y=f(fi[i]+y*0x1p-100f), 1); sink+=y;}while(0)
#define V32N(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; memcpy(&v,fi+i,sizeof v); v=f(v); memcpy(fo+i,&v,sizeof v);}, {VT v; memcpy(&v,fi+i,sizeof v); y=f(v+y*0x1p-100f);}, L); sink+=y[0];}while(0)
#define S64N(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, dO[i]=f(di[i]), y=f(di[i]+y*0x1p-200), 1); sink+=y;}while(0)
#define V64N(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; memcpy(&v,di+i,sizeof v); v=f(v); memcpy(dO+i,&v,sizeof v);}, {VT v; memcpy(&v,di+i,sizeof v); y=f(v+y*0x1p-200);}, L); sink+=y[0];}while(0)
/* Functions of two arguments: the second from fj, dj. */
#define S32N2(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, fo[i]=f(fi[i],fj[i]), y=f(fi[i]+y*0x1p-100f,fj[i]), 1); sink+=y;}while(0)
#define V32N2(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; VT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,fj+i,sizeof w); v=f(v,w); memcpy(fo+i,&v,sizeof v);}, {VT v; VT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,fj+i,sizeof w); y=f(v+y*0x1p-100f,w);}, L); sink+=y[0];}while(0)
#define S64N2(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, dO[i]=f(di[i],dj[i]), y=f(di[i]+y*0x1p-200,dj[i]), 1); sink+=y;}while(0)
#define V64N2(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; VT w; memcpy(&v,di+i,sizeof v); memcpy(&w,dj+i,sizeof w); v=f(v,w); memcpy(dO+i,&v,sizeof v);}, {VT v; VT w; memcpy(&v,di+i,sizeof v); memcpy(&w,dj+i,sizeof w); y=f(v+y*0x1p-200,w);}, L); sink+=y[0];}while(0)
/* pown: the integer from nj, IT the vector of L of them. */
#define S32N3(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, fo[i]=f(fi[i],nj[i]), y=f(fi[i]+y*0x1p-100f,nj[i]), 1); sink+=y;}while(0)
#define V32N3(f,VT,IT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; IT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,nj+i,sizeof w); v=f(v,w); memcpy(fo+i,&v,sizeof v);}, {VT v; IT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,nj+i,sizeof w); y=f(v+y*0x1p-100f,w);}, L); sink+=y[0];}while(0)
#define S64N3(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, dO[i]=f(di[i],nj[i]), y=f(di[i]+y*0x1p-200,nj[i]), 1); sink+=y;}while(0)
#define V64N3(f,VT,IT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; IT w; memcpy(&v,di+i,sizeof v); memcpy(&w,nj+i,sizeof w); v=f(v,w); memcpy(dO+i,&v,sizeof v);}, {VT v; IT w; memcpy(&v,di+i,sizeof v); memcpy(&w,nj+i,sizeof w); y=f(v+y*0x1p-200,w);}, L); sink+=y[0];}while(0)
/* The interval versions of pown: lo into fo or dO, hi into fp or dp. */
#define S32N3I(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, {mathri_f32_in r=f(fi[i],nj[i]); fo[i]=r.lo; fp[i]=r.hi;}, y=f(fi[i]+y*0x1p-100f,nj[i]).lo, 1); sink+=y+fp[0];}while(0)
#define V32N3I(f,VT,IT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; IT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,nj+i,sizeof w); VT##_in r=f(v,w); memcpy(fo+i,&r.lo,sizeof v); memcpy(fp+i,&r.hi,sizeof v);}, {VT v; IT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,nj+i,sizeof w); y=f(v+y*0x1p-100f,w).lo;}, L); sink+=y[0]+fp[0];}while(0)
#define S64N3I(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, {mathri_f64_in r=f(di[i],nj[i]); dO[i]=r.lo; dp[i]=r.hi;}, y=f(di[i]+y*0x1p-200,nj[i]).lo, 1); sink+=y+dp[0];}while(0)
#define V64N3I(f,VT,IT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; IT w; memcpy(&v,di+i,sizeof v); memcpy(&w,nj+i,sizeof w); VT##_in r=f(v,w); memcpy(dO+i,&r.lo,sizeof v); memcpy(dp+i,&r.hi,sizeof v);}, {VT v; IT w; memcpy(&v,di+i,sizeof v); memcpy(&w,nj+i,sizeof w); y=f(v+y*0x1p-200,w).lo;}, L); sink+=y[0]+dp[0];}while(0)
/* The interval versions of two arguments: lo into fo or dO, hi into fp or dp. */
#define S32I2(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, {mathri_f32_in r=f(fi[i],fj[i]); fo[i]=r.lo; fp[i]=r.hi;}, y=f(fi[i]+y*0x1p-100f,fj[i]).lo, 1); sink+=y+fp[0];}while(0)
#define V32I2(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; VT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,fj+i,sizeof w); VT##_in r=f(v,w); memcpy(fo+i,&r.lo,sizeof v); memcpy(fp+i,&r.hi,sizeof v);}, {VT v; VT w; memcpy(&v,fi+i,sizeof v); memcpy(&w,fj+i,sizeof w); y=f(v+y*0x1p-100f,w).lo;}, L); sink+=y[0]+fp[0];}while(0)
#define S64I2(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, {mathri_f64_in r=f(di[i],dj[i]); dO[i]=r.lo; dp[i]=r.hi;}, y=f(di[i]+y*0x1p-200,dj[i]).lo, 1); sink+=y+dp[0];}while(0)
#define V64I2(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; VT w; memcpy(&v,di+i,sizeof v); memcpy(&w,dj+i,sizeof w); VT##_in r=f(v,w); memcpy(dO+i,&r.lo,sizeof v); memcpy(dp+i,&r.hi,sizeof v);}, {VT v; VT w; memcpy(&v,di+i,sizeof v); memcpy(&w,dj+i,sizeof w); y=f(v+y*0x1p-200,w).lo;}, L); sink+=y[0]+dp[0];}while(0)
/* The interval versions of one binary32 argument. */
#define S32I(f,nm) do{const char*name=nm; if(skip(name)) break; float y=0; LOOP(float,fi,fo, {mathri_f32_in r=f(fi[i]); fo[i]=r.lo; fp[i]=r.hi;}, y=f(fi[i]+y*0x1p-100f).lo, 1); sink+=y+fp[0];}while(0)
#define V32I(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(float,fi,fo, {VT v; memcpy(&v,fi+i,sizeof v); VT##_in r=f(v); memcpy(fo+i,&r.lo,sizeof v); memcpy(fp+i,&r.hi,sizeof v);}, {VT v; memcpy(&v,fi+i,sizeof v); y=f(v+y*0x1p-100f).lo;}, L); sink+=y[0]+fp[0];}while(0)
/* The interval versions of one binary64 argument. */
#define S64I(f,nm) do{const char*name=nm; if(skip(name)) break; double y=0; LOOP(double,di,dO, {mathri_f64_in r=f(di[i]); dO[i]=r.lo; dp[i]=r.hi;}, y=f(di[i]+y*0x1p-200).lo, 1); sink+=y+dp[0];}while(0)
#define V64I(f,VT,L,nm) do{const char*name=nm; if(skip(name)) break; VT y={0}; LOOP(double,di,dO, {VT v; memcpy(&v,di+i,sizeof v); VT##_in r=f(v); memcpy(dO+i,&r.lo,sizeof v); memcpy(dp+i,&r.hi,sizeof v);}, {VT v; memcpy(&v,di+i,sizeof v); y=f(v+y*0x1p-200).lo;}, L); sink+=y[0]+dp[0];}while(0)
#define S32(f) S32N(f,#f)
#define S64(f) S64N(f,#f)
/* The inputs of a family: 0 |x| <= pi/2, 1 |x| (the logarithms, rsqrt), 2 |x| <= 1 (asin, acos,
   atanh), 3 |x|, |y| <= 1 (hypotf, hypot, atan2f), 4 1 + |x| (acosh), 5 0 < x <= pi/2, |y| <= 4
   (the powers, compoundn: n from -4 to 4), 6 as 5 with n != 0 (rootn, whose NaN at n = 0 would
   stay in the latency chain). */
static int cls(const char *func){
  if(strncmp(func,"pow",3)==0 || strncmp(func,"compoundn",9)==0) return 5;
  if(strncmp(func,"rootn",5)==0) return 6;
  if(strncmp(func,"hypot",5)==0 || strncmp(func,"atan2",5)==0) return 3;
  if(strncmp(func,"acosh",5)==0) return 4;
  if(strncmp(func,"atanh",5)==0) return 2;
  if(strncmp(func,"asinh",5)==0) return 0;
  if(strncmp(func,"rsqrt",5)==0) return 1;
  return strncmp(func,"log",3)==0 ? 1 : strncmp(func,"asin",4)==0 || strncmp(func,"acos",4)==0 ? 2 : 0;
}
/* Every program (mathri_impls) of the families of input class c. */
static void impls(int c){
  for(unsigned k=0;k<mathri_nimpls;k++){
    const mathri_impl *p=&mathri_impls[k];
    if(cls(p->func)!=c) continue;
    char label[64]; snprintf(label,sizeof label,p->lanes==1?"%s":"%s_x%d",p->name,p->lanes);
    if(p->args==3 && p->acc==-2){ /* the interval versions of pown */
      if(p->bits==32) switch(p->lanes){
        case 1: { mathri_f32_in (*f)(float,int64_t)=(mathri_f32_in (*)(float,int64_t))p->fn; S32N3I(f,label); break; }
        case 4: { mathri_f32x4_in (*f)(mathri_f32x4,mathri_i64x4)=(mathri_f32x4_in (*)(mathri_f32x4,mathri_i64x4))p->fn; V32N3I(f,mathri_f32x4,mathri_i64x4,4,label); break; }
        case 8: { mathri_f32x8_in (*f)(mathri_f32x8,mathri_i64x8)=(mathri_f32x8_in (*)(mathri_f32x8,mathri_i64x8))p->fn; V32N3I(f,mathri_f32x8,mathri_i64x8,8,label); break; }
        case 16: { mathri_f32x16_in (*f)(mathri_f32x16,mathri_i64x16)=(mathri_f32x16_in (*)(mathri_f32x16,mathri_i64x16))p->fn; V32N3I(f,mathri_f32x16,mathri_i64x16,16,label); break; }
      } else switch(p->lanes){
        case 1: { mathri_f64_in (*f)(double,int64_t)=(mathri_f64_in (*)(double,int64_t))p->fn; S64N3I(f,label); break; }
        case 2: { mathri_f64x2_in (*f)(mathri_f64x2,mathri_i64x2)=(mathri_f64x2_in (*)(mathri_f64x2,mathri_i64x2))p->fn; V64N3I(f,mathri_f64x2,mathri_i64x2,2,label); break; }
        case 4: { mathri_f64x4_in (*f)(mathri_f64x4,mathri_i64x4)=(mathri_f64x4_in (*)(mathri_f64x4,mathri_i64x4))p->fn; V64N3I(f,mathri_f64x4,mathri_i64x4,4,label); break; }
        case 8: { mathri_f64x8_in (*f)(mathri_f64x8,mathri_i64x8)=(mathri_f64x8_in (*)(mathri_f64x8,mathri_i64x8))p->fn; V64N3I(f,mathri_f64x8,mathri_i64x8,8,label); break; }
      }
      continue;
    }
    if(p->args==3){ /* a float or double and an int64_t (pown) */
      if(p->bits==32) switch(p->lanes){
        case 1: { float (*f)(float,int64_t)=(float (*)(float,int64_t))p->fn; S32N3(f,label); break; }
        case 4: { mathri_f32x4 (*f)(mathri_f32x4,mathri_i64x4)=(mathri_f32x4 (*)(mathri_f32x4,mathri_i64x4))p->fn; V32N3(f,mathri_f32x4,mathri_i64x4,4,label); break; }
        case 8: { mathri_f32x8 (*f)(mathri_f32x8,mathri_i64x8)=(mathri_f32x8 (*)(mathri_f32x8,mathri_i64x8))p->fn; V32N3(f,mathri_f32x8,mathri_i64x8,8,label); break; }
        case 16: { mathri_f32x16 (*f)(mathri_f32x16,mathri_i64x16)=(mathri_f32x16 (*)(mathri_f32x16,mathri_i64x16))p->fn; V32N3(f,mathri_f32x16,mathri_i64x16,16,label); break; }
      } else switch(p->lanes){
        case 1: { double (*f)(double,int64_t)=(double (*)(double,int64_t))p->fn; S64N3(f,label); break; }
        case 2: { mathri_f64x2 (*f)(mathri_f64x2,mathri_i64x2)=(mathri_f64x2 (*)(mathri_f64x2,mathri_i64x2))p->fn; V64N3(f,mathri_f64x2,mathri_i64x2,2,label); break; }
        case 4: { mathri_f64x4 (*f)(mathri_f64x4,mathri_i64x4)=(mathri_f64x4 (*)(mathri_f64x4,mathri_i64x4))p->fn; V64N3(f,mathri_f64x4,mathri_i64x4,4,label); break; }
        case 8: { mathri_f64x8 (*f)(mathri_f64x8,mathri_i64x8)=(mathri_f64x8 (*)(mathri_f64x8,mathri_i64x8))p->fn; V64N3(f,mathri_f64x8,mathri_i64x8,8,label); break; }
      }
      continue;
    }
    if(p->args==1 && p->acc==-2 && p->bits==32){
      switch(p->lanes){
        case 1: { mathri_f32_in (*f)(float)=(mathri_f32_in (*)(float))p->fn; S32I(f,label); break; }
        case 4: { mathri_f32x4_in (*f)(mathri_f32x4)=(mathri_f32x4_in (*)(mathri_f32x4))p->fn; V32I(f,mathri_f32x4,4,label); break; }
        case 8: { mathri_f32x8_in (*f)(mathri_f32x8)=(mathri_f32x8_in (*)(mathri_f32x8))p->fn; V32I(f,mathri_f32x8,8,label); break; }
        case 16: { mathri_f32x16_in (*f)(mathri_f32x16)=(mathri_f32x16_in (*)(mathri_f32x16))p->fn; V32I(f,mathri_f32x16,16,label); break; }
      }
      continue;
    }
    if(p->args==1 && p->acc==-2 && p->bits==64){
      switch(p->lanes){
        case 1: { mathri_f64_in (*f)(double)=(mathri_f64_in (*)(double))p->fn; S64I(f,label); break; }
        case 2: { mathri_f64x2_in (*f)(mathri_f64x2)=(mathri_f64x2_in (*)(mathri_f64x2))p->fn; V64I(f,mathri_f64x2,2,label); break; }
        case 4: { mathri_f64x4_in (*f)(mathri_f64x4)=(mathri_f64x4_in (*)(mathri_f64x4))p->fn; V64I(f,mathri_f64x4,4,label); break; }
        case 8: { mathri_f64x8_in (*f)(mathri_f64x8)=(mathri_f64x8_in (*)(mathri_f64x8))p->fn; V64I(f,mathri_f64x8,8,label); break; }
      }
      continue;
    }
    if(p->args==2 && p->acc==-2){
      if(p->bits==32) switch(p->lanes){
        case 1: { mathri_f32_in (*f)(float,float)=(mathri_f32_in (*)(float,float))p->fn; S32I2(f,label); break; }
        case 4: { mathri_f32x4_in (*f)(mathri_f32x4,mathri_f32x4)=(mathri_f32x4_in (*)(mathri_f32x4,mathri_f32x4))p->fn; V32I2(f,mathri_f32x4,4,label); break; }
        case 8: { mathri_f32x8_in (*f)(mathri_f32x8,mathri_f32x8)=(mathri_f32x8_in (*)(mathri_f32x8,mathri_f32x8))p->fn; V32I2(f,mathri_f32x8,8,label); break; }
        case 16: { mathri_f32x16_in (*f)(mathri_f32x16,mathri_f32x16)=(mathri_f32x16_in (*)(mathri_f32x16,mathri_f32x16))p->fn; V32I2(f,mathri_f32x16,16,label); break; }
      } else switch(p->lanes){
        case 1: { mathri_f64_in (*f)(double,double)=(mathri_f64_in (*)(double,double))p->fn; S64I2(f,label); break; }
        case 2: { mathri_f64x2_in (*f)(mathri_f64x2,mathri_f64x2)=(mathri_f64x2_in (*)(mathri_f64x2,mathri_f64x2))p->fn; V64I2(f,mathri_f64x2,2,label); break; }
        case 4: { mathri_f64x4_in (*f)(mathri_f64x4,mathri_f64x4)=(mathri_f64x4_in (*)(mathri_f64x4,mathri_f64x4))p->fn; V64I2(f,mathri_f64x4,4,label); break; }
        case 8: { mathri_f64x8_in (*f)(mathri_f64x8,mathri_f64x8)=(mathri_f64x8_in (*)(mathri_f64x8,mathri_f64x8))p->fn; V64I2(f,mathri_f64x8,8,label); break; }
      }
      continue;
    }
    if(p->args==2){
      if(p->bits==32) switch(p->lanes){
        case 1: { float (*f)(float,float)=(float (*)(float,float))p->fn; S32N2(f,label); break; }
        case 4: { mathri_f32x4 (*f)(mathri_f32x4,mathri_f32x4)=(mathri_f32x4 (*)(mathri_f32x4,mathri_f32x4))p->fn; V32N2(f,mathri_f32x4,4,label); break; }
        case 8: { mathri_f32x8 (*f)(mathri_f32x8,mathri_f32x8)=(mathri_f32x8 (*)(mathri_f32x8,mathri_f32x8))p->fn; V32N2(f,mathri_f32x8,8,label); break; }
        case 16: { mathri_f32x16 (*f)(mathri_f32x16,mathri_f32x16)=(mathri_f32x16 (*)(mathri_f32x16,mathri_f32x16))p->fn; V32N2(f,mathri_f32x16,16,label); break; }
      } else switch(p->lanes){
        case 1: { double (*f)(double,double)=(double (*)(double,double))p->fn; S64N2(f,label); break; }
        case 2: { mathri_f64x2 (*f)(mathri_f64x2,mathri_f64x2)=(mathri_f64x2 (*)(mathri_f64x2,mathri_f64x2))p->fn; V64N2(f,mathri_f64x2,2,label); break; }
        case 4: { mathri_f64x4 (*f)(mathri_f64x4,mathri_f64x4)=(mathri_f64x4 (*)(mathri_f64x4,mathri_f64x4))p->fn; V64N2(f,mathri_f64x4,4,label); break; }
        case 8: { mathri_f64x8 (*f)(mathri_f64x8,mathri_f64x8)=(mathri_f64x8 (*)(mathri_f64x8,mathri_f64x8))p->fn; V64N2(f,mathri_f64x8,8,label); break; }
      }
      continue;
    }
    if(p->bits==32) switch(p->lanes){
      case 1: { float (*f)(float)=(float (*)(float))p->fn; S32N(f,label); break; }
      case 4: { mathri_f32x4 (*f)(mathri_f32x4)=(mathri_f32x4 (*)(mathri_f32x4))p->fn; V32N(f,mathri_f32x4,4,label); break; }
      case 8: { mathri_f32x8 (*f)(mathri_f32x8)=(mathri_f32x8 (*)(mathri_f32x8))p->fn; V32N(f,mathri_f32x8,8,label); break; }
      case 16: { mathri_f32x16 (*f)(mathri_f32x16)=(mathri_f32x16 (*)(mathri_f32x16))p->fn; V32N(f,mathri_f32x16,16,label); break; }
    } else switch(p->lanes){
      case 1: { double (*f)(double)=(double (*)(double))p->fn; S64N(f,label); break; }
      case 2: { mathri_f64x2 (*f)(mathri_f64x2)=(mathri_f64x2 (*)(mathri_f64x2))p->fn; V64N(f,mathri_f64x2,2,label); break; }
      case 4: { mathri_f64x4 (*f)(mathri_f64x4)=(mathri_f64x4 (*)(mathri_f64x4))p->fn; V64N(f,mathri_f64x4,4,label); break; }
      case 8: { mathri_f64x8 (*f)(mathri_f64x8)=(mathri_f64x8 (*)(mathri_f64x8))p->fn; V64N(f,mathri_f64x8,8,label); break; }
    }
  }
}
int main(int argc, char **argv){
  if(argc>1) filt=argv[1];
  cyc_init();
  srand(1); for(int i=0;i<NA;i++){ fi[i]=0x1.921fb6p0f*(2.0f*rand()/(float)RAND_MAX-1.0f); di[i]=0x1.921fb54442d18p0*(2.0*rand()/(double)RAND_MAX-1.0);}
  S32(sinf); S32(cosf); S32(tanf); S32(exp2f); S32(expf); S32(atanf); S64(atan); S64(sin); S64(cos); S64(tan); S64(exp2); S64(exp);
  S32(sinhf); S32(coshf); S32(tanhf); S32(asinhf); S64(sinh); S64(cosh); S64(tanh); S64(asinh);
  S32(expm1f); S64(expm1);
  S32(erff); S64(erf);
  S32(erfcf); S64(erfc);
  S32(cbrtf); S64(cbrt);
  S32(tgammaf); S64(tgamma);
  S32(lgammaf); S64(lgamma);
#ifdef __APPLE__
  S32(__sinpif); S32(__cospif); S32(__tanpif); S64(__sinpi); S64(__cospi); S64(__tanpi);
  S32(__exp10f); S64(__exp10);
#elif defined(__GLIBC__)
  S32(exp10f); S64(exp10);
#if __GLIBC__ > 2 || __GLIBC_MINOR__ >= 40 /* the libm column only: glibc has exp2m1 from 2.40 */
  S32(exp2m1f); S64(exp2m1);
  S32(exp10m1f); S64(exp10m1);
#endif
#endif
  CM(S32(cr_sinf); S64(cr_sin); S32(cr_cosf); S64(cr_cos); S32(cr_tanf); S64(cr_tan); S32(cr_exp2f);
     S64(cr_exp2); S32(cr_expf); S64(cr_exp); S32(cr_atanf); S64(cr_atan); S32(cr_sinhf); S64(cr_sinh);
     S32(cr_coshf); S64(cr_cosh); S32(cr_tanhf); S64(cr_tanh); S32(cr_asinhf); S64(cr_asinh); S32(cr_expm1f);
     S64(cr_expm1); S32(cr_erff); S64(cr_erf); S32(cr_erfcf); S64(cr_erfc); S32(cr_cbrtf); S64(cr_cbrt);
     S32(cr_tgammaf); S64(cr_tgamma); S32(cr_lgammaf); S64(cr_lgamma); S32(cr_exp10f); S64(cr_exp10);
     S32(cr_exp2m1f); S64(cr_exp2m1); S32(cr_exp10m1f); S64(cr_exp10m1); S32(cr_sinpif); S64(cr_sinpi);
     S32(cr_cospif); S64(cr_cospi); S32(cr_tanpif); S64(cr_tanpi); S32(cr_atanpif); S64(cr_atanpi);)
  impls(0);
  for(int i=0;i<NA;i++){ fi[i]=fabsf(fi[i]); di[i]=fabs(di[i]); }
  S32(log2f); S32(logf); S64(log2); S64(log);
  S32(log10f); S64(log10);
  S32(log1pf); S64(log1p);
#if defined(__GLIBC__) && (__GLIBC__ > 2 || __GLIBC_MINOR__ >= 40) /* glibc has log2p1 from 2.40 */
  S32(log2p1f); S64(log2p1);
#endif
#if defined(__GLIBC__) && (__GLIBC__ > 2 || __GLIBC_MINOR__ >= 40) /* glibc has log10p1 from 2.40 */
  S32(log10p1f); S64(log10p1);
#endif
  CM(S32(cr_log2f); S64(cr_log2); S32(cr_logf); S64(cr_log); S32(cr_log10f); S64(cr_log10); S32(cr_log1pf);
     S64(cr_log1p); S32(cr_log2p1f); S64(cr_log2p1); S32(cr_log10p1f); S64(cr_log10p1); S32(cr_rsqrtf);
     S64(cr_rsqrt);)
  impls(1);
  srand(1); for(int i=0;i<NA;i++){ fi[i]=2.0f*rand()/(float)RAND_MAX-1.0f; di[i]=2.0*rand()/(double)RAND_MAX-1.0;}
  S32(asinf); S32(acosf); S64(asin); S64(acos); S32(atanhf); S64(atanh);
  CM(S32(cr_asinf); S64(cr_asin); S32(cr_acosf); S64(cr_acos); S32(cr_atanhf); S64(cr_atanh);
     S32(cr_asinpif); S64(cr_asinpi); S32(cr_acospif); S64(cr_acospi);)
  impls(2);
  srand(2); for(int i=0;i<NA;i++){ fj[i]=2.0f*rand()/(float)RAND_MAX-1.0f; dj[i]=2.0*rand()/(double)RAND_MAX-1.0;}
  S32N2(hypotf,"hypotf"); S64N2(hypot,"hypot"); S32N2(atan2f,"atan2f"); S64N2(atan2,"atan2");
  CM(S32N2(cr_hypotf,"cr_hypotf"); S64N2(cr_hypot,"cr_hypot"); S32N2(cr_atan2f,"cr_atan2f");
     S64N2(cr_atan2,"cr_atan2"); S32N2(cr_atan2pif,"cr_atan2pif"); S64N2(cr_atan2pi,"cr_atan2pi");)
  impls(3);
  for(int i=0;i<NA;i++){ fi[i]=1.0f+0x1.921fb6p0f*fabsf(fi[i]); di[i]=1.0+0x1.921fb54442d18p0*fabs(di[i]); }
  S32(acoshf); S64(acosh);
  CM(S32(cr_acoshf); S64(cr_acosh);)
  impls(4);
  srand(3); for(int i=0;i<NA;i++){ fi[i]=0x1.921fb6p0f*((rand()+1.0f)/((float)RAND_MAX+1.0f)); di[i]=0x1.921fb54442d18p0*((rand()+1.0)/((double)RAND_MAX+1.0));
    fj[i]=4.0f*(2.0f*rand()/(float)RAND_MAX-1.0f); dj[i]=4.0*(2.0*rand()/(double)RAND_MAX-1.0); nj[i]=rand()%9-4;}
  S32N2(powf,"powf"); S64N2(pow,"pow");
  CM(S32N2(cr_powf,"cr_powf"); S64N2(cr_pow,"cr_pow");)
  impls(5);
  for(int i=0;i<NA;i++) if(nj[i]==0) nj[i]=(i&1)?1:-1;
  impls(6);
}
