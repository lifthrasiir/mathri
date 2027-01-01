/* The tables of README.md and docs/: the latency (per call, each input depending on the previous result)
 * and the throughput (per element) of every program of mathri.h, mathri_special.h and mathri_complex.h,
 * SPMD versions included, and of other libraries. tools/bench/bench_table.py builds and runs it, and
 * docs/timings.md tells the method.
 *
 *   bench_table [FILTER]     the functions whose names (or whose family's) contain FILTER, or one of several
 *                            separated by commas; with a `=` before it, the family of just that name (`=j0,=j0f`)
 *   bench_table --domains    the domains of every family instead: `function domain set`
 *
 * One binary times either Mathri or, with -DMATHRI_BENCH_LIBS, the libraries: the system's libm, and those
 * of tools/bench/bench_libs.sh with -DMATHRI_BENCH_CORE_MATH, _LLVM, _MUSL, _GSL, _CEPHES, _METALLIC and _PXFM (that
 * build only needs mathri.h, not the library). On x86 the target must be named (-march=native): its baseline has
 * no FMA, and only the vector widths that the target has are timed. With
 * -DMATHRI_NO_FMA it times the FMA-free programs.
 *
 * Every function is timed on two domains (`fams`): "typical", uniform over a small range, and
 * "log-uniform", over all of the function's domain, every binade as likely as any other.
 *
 * An interval version (`_in`) stores both ends, its latency chained through lo, and so do sincos and sincospi
 * their two results, chained through the sine; a function of two or three arguments is chained through the
 * first, a complex one through both parts.
 *
 * With -DMATHRI_BENCH_RM=FE_DOWNWARD (or FE_UPWARD, FE_TOWARDZERO) and -frounding-math it times every
 * function in that rounding mode. Each line gives, separated by tabs, the library, the family, the function,
 * the domain, then the latency and the throughput in ns, then in core cycles, then the percentage of the
 * timings that nothing disturbed (bench_cycles.h): the cycles of a line with less than about 90 are too high,
 * by an unknown amount; and the gauge that 90% of them stayed below, to be compared with the least of all runs. The tables give the cycles; the ns move with the clock frequency. The last line of the
 * standard error tells whether the cycles were counted or derived from the clock. */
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
#include "bench_cycles.h"
/* The inputs: up to four parts (the real and imaginary parts of two complex arguments), or the integers n. */
static float x32[4][NA], o32[2][NA]; static double x64[4][NA], o64[2][NA]; static int64_t xn[NA];
static int nparts, ints; /* what the function at hand uses */
static unsigned long long rng_s;
static unsigned long long rng(void){ unsigned long long z=(rng_s+=0x9e3779b97f4a7c15ull); /* splitmix64 */
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; return z^(z>>31); }
static double rng01(void){ return (double)(rng()>>11)*0x1p-53; }
/* the inputs from lo to hi - 1 among themselves */
static void shuffle(int bits, int lo, int hi){
  for(int i=hi-1;i>lo;i--){ int j=lo+(int)(((rng()>>32)*(unsigned long long)(i-lo+1))>>32);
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
/* The integers n: from -4 to 4 on the typical domain, else +-2^e, e uniform in [0, 63), or [0, 31) for an int32_t,
   rounded down. */
enum { NZ=1 /* n != 0 */, ODD=2 /* x > 0 or n odd */, YINT=4 /* x > 0 or y an integer */,
  LEG=8 /* |y| <= |x|: exchanged where it is not */ };
typedef struct { const char *func; range r[NDOM][3]; const char *set[NDOM]; int fix; } fam;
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
#define THREE(f,t,u,v,l,m,n,ts,ls) {f,{{t,u,v},{l,m,n}},{ts,ls},0}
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
#define PONE(f) ONE(f,PPI2,POS,"(0, π/2]","(0, ∞)")
#define PTWO(f) TWO(f,PPI2,PPI2,POS,POS,"(0, π/2]²","(0, ∞)²")
  PONE("chi"), PONE("ci"), PONE("k0"), PONE("k1"), PONE("k2"), PONE("k0e"), PONE("k1e"), PONE("y0"), PONE("y1"),
  PTWO("gamma_p"), PTWO("gamma_q"), PTWO("lbeta"), PTWO("kl_div"), PTWO("rel_entr"),
  {"powm1",{{PPI2,FOUR},{ALL,ALL}},{"(0, π/2] × [-4, 4]","(-∞, ∞)², x > 0 or y ∈ ℤ"},YINT},
  {"cathetus",{{UNIT,UNIT},{ALL,ALL}},{"[-1, 1]², |y| ≤ |x|","(-∞, ∞)², |y| ≤ |x|"},LEG},
#define GT1T {1,1+P,OLO}
#define GT1 {1,INF,OLO|OHI}
  TWO("zeta",GT1T,PPI2,GT1,POS,"(1, 1+π/2] × (0, π/2]","(1, ∞) × (0, ∞)"),
  TWO("ellint_1",OUNIT,PI2,OUNIT,ALL,"(-1, 1) × [-π/2, π/2]","(-1, 1) × (-∞, ∞)"),
  TWO("ellint_2",OUNIT,PI2,OUNIT,ALL,"(-1, 1) × [-π/2, π/2]","(-1, 1) × (-∞, ∞)"),
  TWO("comp_ellint_3",OUNIT,OUNIT,OUNIT,ALL,"(-1, 1)²","(-1, 1) × (-∞, ∞)"),
  THREE("ellint_3",OUNIT,OUNIT,PI2,OUNIT,ALL,ALL,"(-1, 1)² × [-π/2, π/2]","(-1, 1) × (-∞, ∞)²"),
  THREE("betainc_reg",PPI2,PPI2,O01,POS,POS,O01,"(0, π/2]² × (0, 1)","(0, ∞)² × (0, 1)"),
  THREE("betainc_reg_inv",PPI2,PPI2,O01,POS,POS,O01,"(0, π/2]² × (0, 1)","(0, ∞)² × (0, 1)"),
  THREE("betaincc_reg_inv",PPI2,PPI2,O01,POS,POS,O01,"(0, π/2]² × (0, 1)","(0, ∞)² × (0, 1)"),
  TWO("gamma_p_inv",PPI2,O01,POS,O01,"(0, π/2] × (0, 1)","(0, ∞) × (0, 1)"),
  TWO("gamma_q_inv",PPI2,O01,POS,O01,"(0, π/2] × (0, 1)","(0, ∞) × (0, 1)"),
  /* the order first, as in C; a function of an integer order takes it last in mathri_impls */
  ONE("jn",PI2,ALL,"{-4, …, 4} × [-π/2, π/2]","±[1, 2³¹) × (-∞, ∞)"), ONE("yn",PPI2,POS,"{-4, …, 4} × (0, π/2]","±[1, 2³¹) × (0, ∞)"),
#define ORD24 {-0x1p24,0x1p24,0}
#define ORDT "[-π/2, π/2] × (0, π/2]"
  TWO("jv",PI2,PPI2,ORD24,POS,ORDT,"[-2²⁴, 2²⁴] × (0, ∞)"), TWO("yv",PI2,PPI2,ORD24,POS,ORDT,"[-2²⁴, 2²⁴] × (0, ∞)"),
  TWO("iv",PI2,PPI2,ALL,POS,ORDT,"(-∞, ∞) × (0, ∞)"), TWO("kv",PI2,PPI2,ALL,POS,ORDT,"(-∞, ∞) × (0, ∞)"),
  THREE("hypot3",UNIT,UNIT,UNIT,ALL,ALL,ALL,"[-1, 1]³","(-∞, ∞)³"),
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
/* PAIR: a struct of two results, the ends of an interval or a sine and a cosine. args is that of mathri_impl:
   1 or 2, 3 for an x and an integer n, 4 for three arguments, 5 for an x and an integer n in the range of int32_t. */
enum { REAL, PAIR, COMPLEX };
typedef struct { const char *lib, *func, *name; int bits, lanes, args, kind; double max_abs; mathri_fnptr fn; } prog;
static const fam *family(const prog *p){
  const fam *t=p->kind==COMPLEX?cfams:fams; size_t n=p->kind==COMPLEX?LEN(cfams):LEN(fams), l=strlen(p->func);
  if(p->bits==32) l--; /* the f */
  for(size_t i=2;i<n;i++) if(strlen(t[i].func)==l && !strncmp(t[i].func,p->func,l)) return &t[i];
  if(p->args==4){ fprintf(stderr,"%s: no inputs in fams\n",p->func); exit(2); } /* no default for three arguments */
  return &t[p->args==2]; }
static void inputs(const prog *p, int dom){
  const fam *m=family(p); const range *r=m->r[dom];
  int parts=p->kind==COMPLEX?2:1; rng_s=1;
  ints=p->args==3||p->args==5; nparts=parts*(p->args==4?3:p->args==2?2:1);
  for(int i=0;i<NA;i++){ double v[4]; int64_t n=0;
    for(int k=0;k<nparts;k++) v[k]=draw(r[k/parts],dom,p->bits);
    if(ints){ do n=dom==TYPICAL ? (int64_t)(rng()%9)-4 : (int64_t)exp2((p->args==5?31:63)*rng01())*(rng()>>63?-1:1); while(n==0 && m->fix&NZ); }
    if((m->fix&YINT && v[1]!=rint(v[1])) || (m->fix&ODD && !(n&1))) v[0]=fabs(v[0]);
    if(m->fix&LEG && fabs(v[1])>fabs(v[0])){ double t=v[0]; v[0]=v[1]; v[1]=t; }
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
/* The throughput, by body on every L-th i, and the latency, by lbody. */
#define LOOP(L, body, lbody) do{ meas mt=meas_new(), ml=meas_new(); rm_on(); \
  for(;meas_next(&mt,shuffle,p->bits);meas_end(&mt)) for(int i=mt.lo;i<mt.hi;i+=L){ body; } \
  const double thr=meas_cycles(&mt)/NA, tns=meas_time(&mt)/NA*1e9, tok=meas_clean(&mt), tw=meas_width(&mt); \
  for(;meas_next(&ml,shuffle,p->bits);meas_end(&ml)) for(int i=ml.lo;i<ml.hi;i+=L){ lbody; } \
  const double lat=meas_cycles(&ml)/NA*L, lns=meas_time(&ml)/NA*L*1e9, lok=meas_clean(&ml), lw=meas_width(&ml); \
  rm_off(); \
  double a=0; for(int i=0;i<NA;i++) a+=p->bits==32?o32[0][i]+o32[1][i]:o64[0][i]+o64[1][i]; sink=a; \
  printf("%s\t%s\t%s",p->lib,p->func,p->name); if(p->lanes>1) printf("_x%d",p->lanes); \
  printf("\t%s\t%.3f\t%.3f\t%.2f\t%.2f\t%.0f\t%.4f\n",dom_names[dom],lns,tns,lat,thr,lok<tok?lok:tok,lw>tw?lw:tw); fflush(stdout); }while(0)
/* The dependence of an input on the previous result y: x + (y & 0), the zero unknown to the compiler. It
   costs an `and` and an addition, and leaves x as it is whatever y is, infinities and NaN included. */
#define DEP(VT,y,m) ((VT)((__typeof__(m))(y) & (m)))
typedef float v4f __attribute__((vector_size(16))); typedef double v2d __attribute__((vector_size(16)));
typedef int32_t m4f __attribute__((vector_size(16))); typedef int64_t m2d __attribute__((vector_size(16)));
#define ZERO(MT,m) MT m={0}; __asm__("":"+m"(m))
static inline __attribute__((always_inline)) float dep32(float y, m4f m){ v4f v; v[0]=y; return DEP(v4f,v,m)[0]; }
static inline __attribute__((always_inline)) double dep64(double y, m2d m){ v2d v; v[0]=y; return DEP(v2d,v,m)[0]; }
#define LD(VT,a) (*(const VT*)memcpy(&(VT){0},(a)+i,sizeof(VT)))
#define A1(X,VT,IT)
#define A2(X,VT,IT) , LD(VT,X[1])
#define A3(X,VT,IT) , LD(IT,xn)
#define A4(X,VT,IT) , LD(VT,X[1]), LD(VT,X[2])
/* The type of the function: result R, an argument VT, and none, another VT, an IT or two more VT. */
#define F1(R,VT,IT) R (*f)(VT)=(R (*)(VT))p->fn
#define F2(R,VT,IT) R (*f)(VT,VT)=(R (*)(VT,VT))p->fn
#define F3(R,VT,IT) R (*f)(VT,IT)=(R (*)(VT,IT))p->fn
#define F4(R,VT,IT) R (*f)(VT,VT,VT)=(R (*)(VT,VT,VT))p->fn
#define SCALAR(B,T,MT,n) { ZERO(MT,m); T y=0; \
  if(p->kind==REAL){ F##n(T,T,int64_t); LOOP(1, o##B[0][i]=f(x##B[0][i] A##n(x##B,T,int64_t)), \
    y=f(x##B[0][i]+dep##B(y,m) A##n(x##B,T,int64_t))); } \
  else { F##n(mathri_f##B##_in,T,int64_t); LOOP(1, mathri_f##B##_in r=f(x##B[0][i] A##n(x##B,T,int64_t)); o##B[0][i]=r.lo; o##B[1][i]=r.hi, \
    y=f(x##B[0][i]+dep##B(y,m) A##n(x##B,T,int64_t)).lo); } \
  sink+=y; }
#define VECTOR(B,L,n) { typedef mathri_f##B##x##L VT; typedef mathri_i64x##L IT; typedef int##B##_t MT __attribute__((vector_size(sizeof(VT)))); \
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
#define CRUN(n) if(p->kind==COMPLEX){ if(p->bits==32) CSCALAR(32,float,m4f,n) else CSCALAR(64,double,m2d,n) }
#ifdef MATHRI_VEC256
#define VEC256(X) X
#else
#define VEC256(X)
#endif
#ifdef MATHRI_VEC512
#define VEC512(X) X
#else
#define VEC512(X)
#endif
#define RUN(n) do{ \
  if(p->bits==32) switch(p->lanes){ \
    case 1: SCALAR(32,float,m4f,n) break; case 4: VECTOR(32,4,n) break; \
    VEC256(case 8: VECTOR(32,8,n) break;) VEC512(case 16: VECTOR(32,16,n) break;) } \
  else switch(p->lanes){ \
    case 1: SCALAR(64,double,m2d,n) break; case 2: VECTOR(64,2,n) break; \
    VEC256(case 4: VECTOR(64,4,n) break;) VEC512(case 8: VECTOR(64,8,n) break;) } }while(0)
static void run1(const prog *p, int dom){ CRUN(1) else RUN(1); }
static void run2(const prog *p, int dom){ CRUN(2) else RUN(2); }
static void run3(const prog *p, int dom){ CRUN(3) else RUN(3); }
static void run4(const prog *p, int dom){ RUN(4); }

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
/* sincos and sincospi, whose two results most libraries write through pointers, as functions that return both, the
   sine first, like Mathri's. */
#define DPAIR(p,n) void p##n##f(float,float*,float*); void p##n(double,double*,double*); \
  static mathri_f32_in p##n##f_r(float x){ mathri_f32_in r; p##n##f(x,&r.lo,&r.hi); return r; } \
  static mathri_f64_in p##n##_r(double x){ mathri_f64_in r; p##n(x,&r.lo,&r.hi); return r; }
#define PR(lib,p,n) {lib,#n "f",#p #n "f",32,1,1,PAIR,0,(mathri_fnptr)p##n##f_r}, {lib,#n,#p #n,64,1,1,PAIR,0,(mathri_fnptr)p##n##_r},
/* those that return a struct */
#define DPRET(m) mathri_f32_in m##f(float); mathri_f64_in m(double);
#define PRET(lib,n,m) {lib,#n "f",#m "f",32,1,1,PAIR,0,(mathri_fnptr)m##f}, {lib,#n,#m,64,1,1,PAIR,0,(mathri_fnptr)m},
/* POSIX has these in binary64 only; glibc and musl have both */
#define BESSEL(X,l,p) X(l,p,j0) X(l,p,j1) X(l,p,y0) X(l,p,y1)
#ifdef MATHRI_BENCH_MUSL
C99(DR1,DR2,DZ1,DZ2,,musl_) DR1(,musl_,exp10) BESSEL(DR1,,musl_) DPAIR(musl_,sincos)
#endif
#ifdef __APPLE__
/* what __sincos and __sincospi of <math.h> call */
mathri_f32_in __sincosf_stret_(float) __asm__("___sincosf_stret"), __sincospif_stret_(float) __asm__("___sincospif_stret");
mathri_f64_in __sincos_stret_(double) __asm__("___sincos_stret"), __sincospi_stret_(double) __asm__("___sincospi_stret");
#elif defined(__GLIBC__)
BESSEL(DR1,,) DPAIR(,sincos)
#endif
/* the functions of C23, those of both formats that CORE-MATH, Metallic and pxfm have; tools/bench/bench_libs.sh has the
   same list */
#define C23(X1,X2,l,p) X1(l,p,sin) X1(l,p,cos) X1(l,p,tan) X1(l,p,asin) X1(l,p,acos) X1(l,p,atan) X1(l,p,sinh) \
  X1(l,p,cosh) X1(l,p,tanh) X1(l,p,asinh) X1(l,p,acosh) X1(l,p,atanh) X1(l,p,sinpi) X1(l,p,cospi) X1(l,p,tanpi) \
  X1(l,p,asinpi) X1(l,p,acospi) X1(l,p,atanpi) X1(l,p,exp) X1(l,p,exp2) X1(l,p,exp10) X1(l,p,expm1) X1(l,p,exp2m1) \
  X1(l,p,exp10m1) X1(l,p,log) X1(l,p,log2) X1(l,p,log10) X1(l,p,log1p) X1(l,p,log2p1) X1(l,p,log10p1) X1(l,p,cbrt) \
  X1(l,p,rsqrt) X1(l,p,erf) X1(l,p,erfc) X1(l,p,tgamma) X1(l,p,lgamma) X2(l,p,hypot) X2(l,p,atan2) X2(l,p,atan2pi) \
  X2(l,p,pow)
#ifdef MATHRI_BENCH_CORE_MATH
C23(DR1,DR2,,cr_) DPAIR(cr_,sincos)
#endif
#ifdef MATHRI_BENCH_METALLIC
C23(DR1,DR2,,metallic_)
#endif
#ifdef MATHRI_BENCH_PXFM
/* pxfm's own names begin with f_ */
#define PXFM_BOTH(X) X(cosm1) X(cot) X(csc) X(sec) X(sinc) X(sincpi) X(erfinv) X(erfcinv) X(erfcx) X(logistic) X(logit) X(sqrt1pm1) \
  X(cotpi) X(digamma) X(i0) X(i0e) X(i1) X(i1e) X(i2) X(j0) X(j1) X(jincpi) X(k0) X(k0e) X(k1) X(k1e) X(log1pmx) X(rcbrt) X(rerf) \
  X(sinmx) X(trigamma) X(y0) X(y1)
#define PXFM_TWO(X) X(beta,beta) X(cathetus,cathetus) X(gamma_p,gamma_p) X(gamma_q,gamma_q) X(lbeta,lnbeta) X(powm1,powm1)
#define PD2(n,g) double pxfm_f_##g(double,double); float pxfm_f_##g##f(float,float);
#define P2(n,g) FN("pxfm",n,pxfm_f_##g,64,2,REAL) FN("pxfm",n##f,pxfm_f_##g##f,32,2,REAL)
#define PD64(n) double pxfm_f_##n(double);
#define PD32(n) float pxfm_f_##n##f(float);
#define P64(n) FN("pxfm",n,pxfm_f_##n,64,1,REAL)
#define P32(n) FN("pxfm",n##f,pxfm_f_##n##f,32,1,REAL)
C23(DR1,DR2,,pxfm_f_) PXFM_BOTH(PD64) PXFM_BOTH(PD32) PXFM_TWO(PD2) DPRET(pxfm_f_sincos) DPRET(pxfm_f_sincospi)
float pxfm_f_k2f(float), pxfm_f_hypot3f(float,float,float), pxfm_f_betainc_regf(float,float,float);
#endif
#ifdef MATHRI_BENCH_LLVM /* tools/bench/bench_libs.sh has the same list */
#define L32(X) X(acos) X(acosh) X(acospi) X(asin) X(asinh) X(asinpi) X(atan) X(atanh) X(cbrt) X(cos) X(cosh) X(cospi) X(erf) \
  X(exp) X(exp10) X(exp10m1) X(exp2) X(exp2m1) X(expm1) X(log) X(log10) X(log1p) X(log2) X(rsqrt) X(sin) X(sinh) X(sinpi) X(tan) \
  X(tanh) X(tanpi)
#define L64(X) X(acos) X(asin) X(asinpi) X(atan) X(cbrt) X(cos) X(exp) X(exp10) X(exp2) X(expm1) X(log) X(log10) X(log1p) X(log2) \
  X(sin) X(tan)
#define D32(n) float llvm_##n##f(float);
#define D64(n) double llvm_##n(double);
L32(D32) L64(D64) DR2(,llvm_,atan2) DR2(,llvm_,hypot) DR2(,llvm_,pow) DPRET(llvm_sincos)
#define T32(n) FN("llvm-libc",n##f,llvm_##n##f,32,1,REAL)
#define T64(n) FN("llvm-libc",n,llvm_##n,64,1,REAL)
#endif
#ifdef MATHRI_BENCH_GSL
/* GSL has binary64 functions only. A special function in binary32 is the binary64 one rounded to
   binary32. gsl_complex has the layout of double _Complex, and is passed like it. */
typedef void gsl_handler(const char*,const char*,int,int); gsl_handler *gsl_set_error_handler_off(void);
#define GSL_ISO(X) X(sin,gsl_sf_sin) X(cos,gsl_sf_cos) X(sinpi,gsl_sf_sin_pi) X(cospi,gsl_sf_cos_pi) X(exp,gsl_sf_exp) X(exp2,gsl_sf_exp2) \
  X(expm1,gsl_sf_expm1) X(log,gsl_sf_log) X(log1p,gsl_sf_log1p) X(asinh,gsl_asinh) X(acosh,gsl_acosh) X(atanh,gsl_atanh) \
  X(erf,gsl_sf_erf) X(erfc,gsl_sf_erfc) X(tgamma,gsl_sf_gamma) X(lgamma,gsl_sf_lngamma)
#define GSL_SPECIAL(X) X(dawson,gsl_sf_dawson) X(erfcx,gsl_sf_erfcx) X(exprel,gsl_sf_exprel) X(log1pexp,gsl_sf_fermi_dirac_0) \
  X(ndtr,gsl_cdf_ugaussian_P) X(ndtri,gsl_cdf_ugaussian_Pinv) X(npdf,gsl_sf_erf_Z) X(rgamma,gsl_sf_gammainv) X(sincpi,gsl_sf_sinc) \
  X(comp_ellint_1,gsl_sf_ellint_Kcomp) X(comp_ellint_2,gsl_sf_ellint_Ecomp) GSL_SPECIAL1(X)
#define GSL_SPECIAL1(X) X(dilog,gsl_sf_dilog) X(expint,gsl_sf_expint_Ei) X(expint_e1,gsl_sf_expint_E1) X(i0,gsl_sf_bessel_I0) \
  X(i1,gsl_sf_bessel_I1) X(lambertw0,gsl_sf_lambert_W0) X(lambertwm1,gsl_sf_lambert_Wm1) X(log1pmx,gsl_sf_log1pmx) \
  X(logcosh,gsl_sf_lncosh) X(shi,gsl_sf_Shi) X(trigamma,gsl_sf_psi_1) \
  X(chi,gsl_sf_Chi) X(ci,gsl_sf_Ci) X(digamma,gsl_sf_psi) X(i0e,gsl_sf_bessel_I0_scaled) X(i1e,gsl_sf_bessel_I1_scaled) \
  X(j0,gsl_sf_bessel_J0) X(j1,gsl_sf_bessel_J1) X(k0,gsl_sf_bessel_K0) X(k0e,gsl_sf_bessel_K0_scaled) X(k1,gsl_sf_bessel_K1) \
  X(k1e,gsl_sf_bessel_K1_scaled) X(riemann_zeta,gsl_sf_zeta) X(si,gsl_sf_Si) X(y0,gsl_sf_bessel_Y0) X(y1,gsl_sf_bessel_Y1)
/* those of two and three arguments; the last ones are called through functions g_<f>, which put the arguments in GSL's
   order, and take its n = -ν. PREC: GSL_PREC_DOUBLE */
#define GSL_TWO(X) X(beta,gsl_sf_beta) X(lbeta,gsl_sf_lnbeta) X(gamma_p,gsl_sf_gamma_inc_P) X(gamma_q,gsl_sf_gamma_inc_Q) X(zeta,gsl_sf_hzeta)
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
GSL_SPECIAL1(GD) GSL_SPECIAL(GD32) GSL_COMPLEX(GDZ)
#define GD2(f,g) double g(double,double); static float g##_32(float x, float y){ return (float)g(x,y); }
#define G2(f,g) {"gsl",#f,GNAME(g),64,1,2,REAL,0,(mathri_fnptr)g}, {"gsl",#f "f",GNAME(g),32,1,2,REAL,0,(mathri_fnptr)g##_32},
GSL_TWO(GD2)
double gsl_sf_bessel_In(int,double), gsl_sf_bessel_Kn(int,double), gsl_hypot3(double,double,double), gsl_sf_beta_inc(double,double,double),
  gsl_sf_ellint_F(double,double,unsigned), gsl_sf_ellint_E(double,double,unsigned), gsl_sf_ellint_Pcomp(double,double,unsigned),
  gsl_sf_ellint_P(double,double,double,unsigned);
#define PREC 0
#define GW1(m,e) static double g_##m(double x){ return e; } static float g_##m##f(float x){ return (float)g_##m(x); }
#define GW2(m,e) static double g_##m(double x, double y){ return e; } static float g_##m##f(float x, float y){ return (float)g_##m(x,y); }
#define GW3(m,e) static double g_##m(double x, double y, double z){ return e; } \
  static float g_##m##f(float x, float y, float z){ return (float)g_##m(x,y,z); }
GW1(i2,gsl_sf_bessel_In(2,x)) GW1(k2,gsl_sf_bessel_Kn(2,x)) GW2(ellint_1,gsl_sf_ellint_F(y,x,PREC)) GW2(ellint_2,gsl_sf_ellint_E(y,x,PREC))
GW2(comp_ellint_3,gsl_sf_ellint_Pcomp(x,-y,PREC)) GW3(ellint_3,gsl_sf_ellint_P(z,x,-y,PREC)) GW3(hypot3,gsl_hypot3(x,y,z))
GW3(betainc_reg,gsl_sf_beta_inc(x,y,z))
#define GW(m,name,args) {"gsl",#m,name,64,1,args,REAL,0,(mathri_fnptr)g_##m}, {"gsl",#m "f",name,32,1,args,REAL,0,(mathri_fnptr)g_##m##f},
double gsl_sf_hypot(double,double), gsl_pow_int(double,int);
double _Complex gsl_complex_pow(double _Complex,double _Complex);
static double pow_int(double x, int64_t n){ return gsl_pow_int(x,(int)n); }
#endif
#ifdef MATHRI_BENCH_CEPHES
/* Cephes, every name with the prefix cephes_. Mathri's name, then Cephes'. Those that Cephes defines on a part
   of the domain only are left out: spence (dilog, no x > 1) and ei (expint, no x < 0); and cacosh, i acos(z),
   whose real part is negative on half of the plane, unlike C's. */
#define CEPHES_BOTH(X) X(sin,sin) X(cos,cos) X(tan,tan) X(asin,asin) X(acos,acos) X(atan,atan) X(sinh,sinh) X(cosh,cosh) X(tanh,tanh) \
  X(asinh,asinh) X(acosh,acosh) X(atanh,atanh) X(exp,exp) X(exp2,exp2) X(exp10,exp10) X(log,log) X(log2,log2) X(log10,log10) \
  X(cbrt,cbrt) X(erf,erf) X(erfc,erfc) X(lgamma,lgam) \
  X(sind,sindg) X(cosd,cosdg) X(tand,tandg) X(cot,cot) X(dawson,dawsn) X(ndtr,ndtr) X(ndtri,ndtri) X(rgamma,rgamma) \
  X(digamma,psi) X(i0,i0) X(i0e,i0e) X(i1,i1) X(i1e,i1e) X(j0,j0) X(j1,j1) X(k0,k0) X(k0e,k0e) X(k1,k1) X(k1e,k1e) X(y0,y0) X(y1,y1)
#define CEPHES_64(X) X(tgamma,gamma) X(expm1,expm1) X(log1p,log1p) X(cosm1,cosm1)
#define CEPHES_32(X) X(expx2,expx2)
#define CEPHES_TWO(X) X(beta,beta) X(gamma_p,igam) X(gamma_q,igamc) X(zeta,zeta)
#define CEPHES_COMPLEX(X) X(cexp,cexp) X(clog,clog) X(csqrt,csqrt) X(csin,csin) X(ccos,ccos) X(ctan,ctan) X(csinh,csinh) \
  X(ccosh,ccosh) X(ctanh,ctanh) X(casin,casin) X(cacos,cacos) X(catan,catan) X(casinh,casinh) X(catanh,catanh) \
  X(ctgamma,cgamma)
#define KD64(m,g) double cephes_##g(double);
#define KD32(m,g) float cephes_##g##f(float);
#define KDZ(m,g) double _Complex cephes_##g(double _Complex); float _Complex cephes_##g##f(float _Complex);
#define KD2(m,g) double cephes_##g(double,double); float cephes_##g##f(float,float);
#define K2(m,g) R2N(#m,"cephes_" #g,cephes_##g)
#define R2N(m,name,g) {"cephes",m,name,64,1,2,REAL,0,(mathri_fnptr)g}, {"cephes",m "f",name "f",32,1,2,REAL,0,(mathri_fnptr)g##f},
#define K64(m,g) {"cephes",#m,"cephes_" #g,64,1,1,REAL,0,(mathri_fnptr)cephes_##g},
#define K32(m,g) {"cephes",#m "f","cephes_" #g "f",32,1,1,REAL,0,(mathri_fnptr)cephes_##g##f},
#define KZ(m,g) {"cephes",#m,"cephes_" #g,64,1,1,COMPLEX,0,(mathri_fnptr)cephes_##g}, \
  {"cephes",#m "f","cephes_" #g "f",32,1,1,COMPLEX,0,(mathri_fnptr)cephes_##g##f},
CEPHES_BOTH(KD64) CEPHES_BOTH(KD32) CEPHES_64(KD64) CEPHES_32(KD32) CEPHES_TWO(KD2) CEPHES_COMPLEX(KDZ) DR2(,cephes_,atan2) DR2(,cephes_,pow)
DZ2(,cephes_,cpow)
double cephes_hypot(double,double), cephes_powi(double,int), cephes_expx2(double,int), cephes_ellpk(double), cephes_ellpe(double);
float cephes_gammaf(float), cephes_cabsf(float _Complex), cephes_powif(float,int), cephes_ellpkf(float), cephes_ellpef(float),
  cephes_expnf(int,float), cephes_knf(int,float), cephes_ivf(float,float), cephes_zetacf(float), cephes_ellikf(float,float), cephes_ellief(float,float),
  cephes_incbetf(float,float,float);
double cephes_expn(int,double), cephes_kn(int,double), cephes_iv(double,double), cephes_zetac(double), cephes_ellik(double,double),
  cephes_ellie(double,double), cephes_incbet(double,double,double), cephes_lbeta(double,double);
int cephes_shichif(float,float*,float*), cephes_sicif(float,float*,float*); void cephes_fresnlf(float,float*,float*);
int cephes_shichi(double,double*,double*), cephes_sici(double,double*,double*), cephes_fresnl(double,double*,double*);
/* the functions of other arguments */
static float k_hypotf(float x, float y){ return cephes_cabsf(CX(float,x,y)); }
static double k_powi(double x, int64_t n){ return cephes_powi(x,(int)n); }
static float k_powif(float x, int64_t n){ return cephes_powif(x,(int)n); }
static double k_expx2(double x){ return cephes_expx2(x,1); }
static double k_expmx2(double x){ return cephes_expx2(x,-1); }
/* of 1 - k^2, without cancellation */
static double k_ellpk(double k){ return cephes_ellpk((1-k)*(1+k)); }
static double k_ellpe(double k){ return cephes_ellpe((1-k)*(1+k)); }
static float k_ellpkf(float k){ return cephes_ellpkf((1-k)*(1+k)); }
static float k_ellpef(float k){ return cephes_ellpef((1-k)*(1+k)); }
/* k_<m> and k_<m>f, for Mathri's m: the expression e of Cephes' g */
#define KW1(m,g,e) static double k_##m(double x){ return (e(cephes_##g)); } static float k_##m##f(float x){ return (e(cephes_##g##f)); }
#define KW2(m,g,e) static double k_##m(double x, double y){ return (e(cephes_##g)); } \
  static float k_##m##f(float x, float y){ return (e(cephes_##g##f)); }
#define E_N1(g) g(1,x)
#define E_N2(g) g(2,x)
#define E_P1(g) 1+g(x)
#define E_PHI(g) g(y,x*x)
KW1(expint_e1,expn,E_N1) KW1(trigamma,zeta,E_N2) KW1(k2,kn,E_N2) KW1(i2,iv,E_N2) KW1(riemann_zeta,zetac,E_P1)
KW2(ellint_1,ellik,E_PHI) KW2(ellint_2,ellie,E_PHI) /* of phi and m = k^2 */
/* those that give two integrals at once */
#define KB(s,c,g) static double k_##s(double x){ double a,b; cephes_##g(x,&a,&b); return a; } \
  static double k_##c(double x){ double a,b; cephes_##g(x,&a,&b); return b; } \
  static float k_##s##f(float x){ float a,b; cephes_##g##f(x,&a,&b); return a; } \
  static float k_##c##f(float x){ float a,b; cephes_##g##f(x,&a,&b); return b; }
KB(shi,chi,shichi) KB(si,ci,sici) KB(fresnel_s,fresnel_c,fresnl)
#endif
static const prog libs[]={
#if defined(__APPLE__)
#define SYS "apple"
#elif defined(__GLIBC__)
#define SYS "glibc"
#elif defined(__MINGW32__)
#define SYS "mingw" /* MinGW-w64's own functions, and those of the UCRT it takes instead */
#endif
#ifdef SYS
  C99(R1,R2,Z1,Z2,SYS,)
#endif
#ifdef __APPLE__ /* reserved names, but in <math.h> */
#define AP(n) FN(SYS,n##f,__##n##f,32,1,REAL) FN(SYS,n,__##n,64,1,REAL)
  AP(sinpi) AP(cospi) AP(tanpi) AP(exp10)
#define B64(l,p,n) FN(l,n,p##n,64,1,REAL)
  BESSEL(B64,SYS,)
#define APR(n) {SYS,#n "f","__" #n "f_stret",32,1,1,PAIR,0,(mathri_fnptr)__##n##f_stret_}, {SYS,#n,"__" #n "_stret",64,1,1,PAIR,0,(mathri_fnptr)__##n##_stret_},
  APR(sincos) APR(sincospi)
#elif defined(__GLIBC__)
  R1(SYS,,exp10) Z1(SYS,,clog10) BESSEL(R1,SYS,) PR(SYS,,sincos)
#if __GLIBC__ > 2 || __GLIBC_MINOR__ >= 40
  R1(SYS,,exp2m1) R1(SYS,,exp10m1) R1(SYS,,log2p1) R1(SYS,,log10p1)
#endif
#elif defined(__MINGW32__)
#define B64(l,p,n) FN(l,n,p##n,64,1,REAL)
  BESSEL(B64,SYS,)
#endif
#ifdef MATHRI_BENCH_CORE_MATH
  C23(R1,R2,"core-math",cr_) PR("core-math",cr_,sincos)
#endif
#ifdef MATHRI_BENCH_LLVM
  L32(T32) L64(T64) R2("llvm-libc",llvm_,atan2) R2("llvm-libc",llvm_,hypot) R2("llvm-libc",llvm_,pow) PRET("llvm-libc",sincos,llvm_sincos)
#endif
#ifdef MATHRI_BENCH_MUSL
  C99(R1,R2,Z1,Z2,"musl",musl_) R1("musl",musl_,exp10) BESSEL(R1,"musl",musl_) PR("musl",musl_,sincos)
#endif
#ifdef MATHRI_BENCH_GSL
  GSL_ISO(G64) GSL_SPECIAL(G64) GSL_SPECIAL(G32) GSL_TWO(G2) GSL_COMPLEX(GZ)
  GW(i2,"gsl_sf_bessel_In",1) GW(k2,"gsl_sf_bessel_Kn",1) GW(ellint_1,"gsl_sf_ellint_F",2) GW(ellint_2,"gsl_sf_ellint_E",2)
  GW(comp_ellint_3,"gsl_sf_ellint_Pcomp",2) GW(ellint_3,"gsl_sf_ellint_P",4) GW(hypot3,"gsl_hypot3",4)
  GW(betainc_reg,"gsl_sf_beta_inc",4)
  {"gsl","hypot","gsl_sf_hypot",64,1,2,REAL,0,(mathri_fnptr)gsl_sf_hypot},
  {"gsl","pown","gsl_pow_int",64,1,3,REAL,-1,(mathri_fnptr)pow_int}, /* n an int: the typical domain only */
  {"gsl","cpow","gsl_complex_pow",64,1,2,COMPLEX,0,(mathri_fnptr)gsl_complex_pow},
#endif
#ifdef MATHRI_BENCH_CEPHES
  CEPHES_BOTH(K64) CEPHES_BOTH(K32) CEPHES_64(K64) CEPHES_32(K32) CEPHES_COMPLEX(KZ)
  R2("cephes",cephes_,atan2) R2("cephes",cephes_,pow) Z2("cephes",cephes_,cpow)
#define K(f,name,bits,args,max,g) {"cephes",f,"cephes_" name,bits,1,args,REAL,max,(mathri_fnptr)g},
  K("tgammaf","gammaf",32,1,-1,cephes_gammaf) /* never returns for x >= 2^24, where its x -= 1 changes nothing */
  K("hypot","hypot",64,2,0,cephes_hypot) K("hypotf","cabsf",32,2,0,k_hypotf)
  K("pown","powi",64,3,-1,k_powi) K("pownf","powif",32,3,-1,k_powif) /* n an int: the typical domain only */
  K("expx2","expx2",64,1,0,k_expx2) K("expmx2","expx2",64,1,0,k_expmx2)
  K("comp_ellint_1","ellpk",64,1,0,k_ellpk) K("comp_ellint_1f","ellpkf",32,1,0,k_ellpkf)
  K("comp_ellint_2","ellpe",64,1,0,k_ellpe) K("comp_ellint_2f","ellpef",32,1,0,k_ellpef)
#define KK(m,name) K(#m,name,64,1,0,k_##m) K(#m "f",name "f",32,1,0,k_##m##f)
  KK(expint_e1,"expn") KK(trigamma,"zeta") KK(k2,"kn") KK(i2,"iv") KK(riemann_zeta,"zetac") KK(shi,"shichi") KK(chi,"shichi")
  KK(si,"sici") KK(ci,"sici") KK(fresnel_s,"fresnl") KK(fresnel_c,"fresnl")
  CEPHES_TWO(K2) R2N("ellint_1","cephes_ellik",k_ellint_1) R2N("ellint_2","cephes_ellie",k_ellint_2) K("lbeta","lbeta",64,2,0,cephes_lbeta)
  K("betainc_reg","incbet",64,4,0,cephes_incbet) 
  K("betainc_regf","incbetf",32,4,-1,cephes_incbetf) /* never returns for some b >= 2^24, for the same reason */
#undef KK
#undef K
#endif
#ifdef MATHRI_BENCH_METALLIC
  C23(R1,R2,"metallic",metallic_)
#endif
#ifdef MATHRI_BENCH_PXFM
  C23(R1,R2,"pxfm",pxfm_f_) PXFM_BOTH(P64) PXFM_BOTH(P32) PXFM_TWO(P2)
  PRET("pxfm",sincos,pxfm_f_sincos) PRET("pxfm",sincospi,pxfm_f_sincospi) FN("pxfm",k2f,pxfm_f_k2f,32,1,REAL)
  FN("pxfm",hypot3f,pxfm_f_hypot3f,32,4,REAL) FN("pxfm",betainc_regf,pxfm_f_betainc_regf,32,4,REAL)
#endif
};
#else
/* tools/bench/bench_table.py writes complex_impls.h from mathri_complex.h, which has no table: the most accurate
   name of each function, X(bits, function, accuracy, args), args as in mathri_impl. */
static const prog complex_impls[]={
#define X(bits,f,a,args) {"mathri",#f,"mathri_" #f "_" #a,bits,1,args,COMPLEX,0,(mathri_fnptr)mathri_##f##_##a},
#include "complex_impls.h"
#undef X
};
#endif

#ifdef MATHRI_BENCH_LIBS
/* Metallic and pxfm are written for round-to-nearest only, and these panic in the other modes, on an index out of
   range, which ends the process: they are called in round-to-nearest only. */
static int rn_only(const prog *p){
  return (!strcmp(p->lib,"metallic") && (!strcmp(p->func,"tgamma") || !strcmp(p->func,"lgamma"))) || !strcmp(p->name,"pxfm_f_powm1f"); }
#endif
static prog *progs; static size_t nprogs;
static void add(prog p){ static size_t cap; if(nprogs==cap){ cap=cap?2*cap:4096; progs=realloc(progs,cap*sizeof *progs); if(!progs) exit(1); }
  progs[nprogs++]=p; }
#ifndef MATHRI_BENCH_LIBS
static void add_impls(const mathri_impl *t, unsigned n){
  for(unsigned k=0;k<n;k++) add((prog){"mathri",t[k].func,t[k].name,t[k].bits,t[k].lanes,t[k].args,t[k].acc<=-2?PAIR:REAL,t[k].max_abs,t[k].fn}); }
#endif
/* whether the name or the function of p contains one of the parts of filt, separated by commas */
static int picked(const prog *p,const char *filt){
  for(;;){ size_t n=strcspn(filt,","); char part[64];
    if(n>=sizeof part){ fprintf(stderr,"filter too long: %s\n",filt); exit(2); }
    memcpy(part,filt,n); part[n]=0;
    if(part[0]=='=' ? !strcmp(p->func,part+1) : strstr(p->name,part) || strstr(p->func,part)) return 1;
    if(!filt[n]) return 0;
    filt+=n+1; } }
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
        if(domains || !picked(p,filt)) continue;
        if(d==LOGU && p->max_abs!=0) continue; /* nothing is promised on all of the domain */
#if defined(MATHRI_BENCH_LIBS) && defined(MATHRI_BENCH_RM)
        if(rn_only(p)) continue;
#endif
        if(!have){ inputs(p,d); have=1; }
        if(p->args==1) run1(p,d); else if(p->args==2) run2(p,d); else if(p->args==4) run4(p,d); else run3(p,d); } } }
  if(!domains) cyc_report();
  return 0;
}
