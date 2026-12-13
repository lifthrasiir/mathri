/* The tables of README.md and docs/: latency (ns per call, each input depending on the previous
 * result) and throughput (ns per element) of every scalar and SPMD function and of the system libm,
 * on |x| <= pi/2 (log2 and log: on |x|; asin, acos and atanh: on |x| <= 1; acosh: on 1 + |x|; hypotf,
 * hypot, atan2f and atan2: on |x|, |y| <= 1, the powers: on 0 < x <= pi/2, |y| <= 4, pown on the
 * integers |n| <= 4, the latency chained through the first argument). Needs every
 * vector width: AArch64, or x86 with AVX-512F. With -DMATHRI_NO_FMA it times the FMA-free programs,
 * leaving out the functions that need FMA. An argument times only the functions whose names contain
 * it (e.g. `bench_table hypot`). An interval version (`_in`) stores both ends, its latency chained
 * through lo. With -DMATHRI_BENCH_RM=FE_DOWNWARD (or FE_UPWARD, FE_TOWARDZERO) and -frounding-math it
 * times every function in that rounding mode. */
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
#define N (1<<16)
static float fi[N], fj[N], fo[N], fp[N]; static double di[N], dj[N], dO[N], dp[N]; static long long nj[N];
volatile double sink;
static const char *filt;
static int skip(const char *name){ return filt && !strstr(name, filt); }
/* The best of up to 20 repetitions, fewer for slow functions (at least 3, or 2 s). */
#define LOOP(T, in, out, body, lbody, L) do{ double best=1e9, lat=1e9, t00=now(); for(int rep=0;rep<20 && (rep<3 || now()-t00<2.0);rep++){ double t0=now(); \
  for(int r=0;r<20;r++) for(int i=0;i<N;i+=L){ body; } double t=(now()-t0)/(20.0*N); if(t<best)best=t; \
  t0=now(); for(int r=0;r<20;r++) for(int i=0;i<N;i+=L){ lbody; } t=(now()-t0)/(20.0*N)*L; if(t<lat)lat=t;} \
  double a=0; for(int i=0;i<N;i++) a+=out[i]; sink=a; printf("%-28s %8.3f %8.3f\n", name, lat*1e9, best*1e9); fflush(stdout);}while(0)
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
/* The inputs of a family: 0 |x| <= pi/2, 1 |x| (the logarithms), 2 |x| <= 1 (asin, acos, atanh), 3 |x|,
   |y| <= 1 (hypotf, hypot, atan2f), 4 1 + |x| (acosh), 5 0 < x <= pi/2, |y| <= 4 (the powers). */
static int cls(const char *func){
  if(strncmp(func,"pow",3)==0) return 5;
  if(strncmp(func,"hypot",5)==0 || strncmp(func,"atan2",5)==0) return 3;
  if(strncmp(func,"acosh",5)==0) return 4;
  if(strncmp(func,"atanh",5)==0) return 2;
  if(strncmp(func,"asinh",5)==0) return 0;
  return strncmp(func,"log",3)==0 ? 1 : strncmp(func,"asin",4)==0 || strncmp(func,"acos",4)==0 ? 2 : 0;
}
/* Every program (mathri_impls) of the families of input class c. */
static void impls(int c){
  for(unsigned k=0;k<mathri_nimpls;k++){
    const mathri_impl *p=&mathri_impls[k];
    if(cls(p->func)!=c) continue;
    char label[64]; snprintf(label,sizeof label,p->lanes==1?"%s":"%s_x%d",p->name,p->lanes);
    if(p->args==3){ /* a float or double and a long long (pown) */
      if(p->bits==32) switch(p->lanes){
        case 1: { float (*f)(float,long long)=(float (*)(float,long long))p->fn; S32N3(f,label); break; }
        case 4: { mathri_f32x4 (*f)(mathri_f32x4,mathri_i64x4)=(mathri_f32x4 (*)(mathri_f32x4,mathri_i64x4))p->fn; V32N3(f,mathri_f32x4,mathri_i64x4,4,label); break; }
        case 8: { mathri_f32x8 (*f)(mathri_f32x8,mathri_i64x8)=(mathri_f32x8 (*)(mathri_f32x8,mathri_i64x8))p->fn; V32N3(f,mathri_f32x8,mathri_i64x8,8,label); break; }
        case 16: { mathri_f32x16 (*f)(mathri_f32x16,mathri_i64x16)=(mathri_f32x16 (*)(mathri_f32x16,mathri_i64x16))p->fn; V32N3(f,mathri_f32x16,mathri_i64x16,16,label); break; }
      } else switch(p->lanes){
        case 1: { double (*f)(double,long long)=(double (*)(double,long long))p->fn; S64N3(f,label); break; }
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
#ifdef MATHRI_BENCH_RM
  if(fesetround(MATHRI_BENCH_RM)) return 1;
#endif
  srand(1); for(int i=0;i<N;i++){ fi[i]=0x1.921fb6p0f*(2.0f*rand()/(float)RAND_MAX-1.0f); di[i]=0x1.921fb54442d18p0*(2.0*rand()/(double)RAND_MAX-1.0);}
  S32(sinf); S32(cosf); S32(tanf); S32(exp2f); S32(expf); S32(atanf); S64(atan); S64(sin); S64(cos); S64(tan); S64(exp2); S64(exp);
  S32(sinhf); S32(coshf); S32(tanhf); S32(asinhf); S64(sinh); S64(cosh); S64(tanh); S64(asinh);
#ifdef __APPLE__
  S32(__sinpif); S32(__cospif); S32(__tanpif); S64(__sinpi); S64(__cospi); S64(__tanpi);
#endif
  impls(0);
  for(int i=0;i<N;i++){ fi[i]=fabsf(fi[i]); di[i]=fabs(di[i]); }
  S32(log2f); S32(logf); S64(log2); S64(log);
  impls(1);
  srand(1); for(int i=0;i<N;i++){ fi[i]=2.0f*rand()/(float)RAND_MAX-1.0f; di[i]=2.0*rand()/(double)RAND_MAX-1.0;}
  S32(asinf); S32(acosf); S64(asin); S64(acos); S32(atanhf); S64(atanh);
  impls(2);
  srand(2); for(int i=0;i<N;i++){ fj[i]=2.0f*rand()/(float)RAND_MAX-1.0f; dj[i]=2.0*rand()/(double)RAND_MAX-1.0;}
  S32N2(hypotf,"hypotf"); S64N2(hypot,"hypot"); S32N2(atan2f,"atan2f"); S64N2(atan2,"atan2");
  impls(3);
  for(int i=0;i<N;i++){ fi[i]=1.0f+0x1.921fb6p0f*fabsf(fi[i]); di[i]=1.0+0x1.921fb54442d18p0*fabs(di[i]); }
  S32(acoshf); S64(acosh);
  impls(4);
  srand(3); for(int i=0;i<N;i++){ fi[i]=0x1.921fb6p0f*((rand()+1.0f)/((float)RAND_MAX+1.0f)); di[i]=0x1.921fb54442d18p0*((rand()+1.0)/((double)RAND_MAX+1.0));
    fj[i]=4.0f*(2.0f*rand()/(float)RAND_MAX-1.0f); dj[i]=4.0*(2.0*rand()/(double)RAND_MAX-1.0); nj[i]=rand()%9-4;}
  S32N2(powf,"powf"); S64N2(pow,"pow");
  impls(5);
}
