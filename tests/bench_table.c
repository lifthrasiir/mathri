/* The tables of README.md and docs/: latency (ns per call, each input depending on the previous
 * result) and throughput (ns per element) of every scalar and SPMD function and of the system libm,
 * on |x| <= pi/2 (log2: on |x|). Needs every vector width: AArch64, or x86 with AVX-512F.
 * With -DMATHRI_NO_FMA it times the FMA-free programs, leaving out the functions that need FMA. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include "mathri.h"
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
#define N (1<<16)
static float fi[N], fo[N]; static double di[N], dO[N];
volatile double sink;
/* The best of up to 20 repetitions, fewer for slow functions (at least 3, or 2 s). */
#define LOOP(T, in, out, body, lbody, L) do{ double best=1e9, lat=1e9, t00=now(); for(int rep=0;rep<20 && (rep<3 || now()-t00<2.0);rep++){ double t0=now(); \
  for(int r=0;r<20;r++) for(int i=0;i<N;i+=L){ body; } double t=(now()-t0)/(20.0*N); if(t<best)best=t; \
  t0=now(); for(int r=0;r<20;r++) for(int i=0;i<N;i+=L){ lbody; } t=(now()-t0)/(20.0*N)*L; if(t<lat)lat=t;} \
  double a=0; for(int i=0;i<N;i++) a+=out[i]; sink=a; printf("%-28s %8.3f %8.3f\n", name, lat*1e9, best*1e9); fflush(stdout);}while(0)
#define S32(f) do{const char*name=#f; float y=0; LOOP(float,fi,fo, fo[i]=f(fi[i]), y=f(fi[i]+y*0x1p-100f), 1); sink+=y;}while(0)
#define V32(f,VT,L) do{const char*name=#f; VT y={0}; LOOP(float,fi,fo, {VT v; memcpy(&v,fi+i,sizeof v); v=f(v); memcpy(fo+i,&v,sizeof v);}, {VT v; memcpy(&v,fi+i,sizeof v); y=f(v+y*0x1p-100f);}, L); sink+=y[0];}while(0)
#define S64(f) do{const char*name=#f; double y=0; LOOP(double,di,dO, dO[i]=f(di[i]), y=f(di[i]+y*0x1p-200), 1); sink+=y;}while(0)
#define V64(f,VT,L) do{const char*name=#f; VT y={0}; LOOP(double,di,dO, {VT v; memcpy(&v,di+i,sizeof v); v=f(v); memcpy(dO+i,&v,sizeof v);}, {VT v; memcpy(&v,di+i,sizeof v); y=f(v+y*0x1p-200);}, L); sink+=y[0];}while(0)
#define F32(f) S32(mathri_sinf_##f); V32(mathri_sinf_##f##_x4,mathri_f32x4,4); V32(mathri_sinf_##f##_x8,mathri_f32x8,8); V32(mathri_sinf_##f##_x16,mathri_f32x16,16)
#define CF32(f) S32(mathri_cosf_##f); V32(mathri_cosf_##f##_x4,mathri_f32x4,4); V32(mathri_cosf_##f##_x8,mathri_f32x8,8); V32(mathri_cosf_##f##_x16,mathri_f32x16,16)
#define F64(f) S64(mathri_sin_##f); V64(mathri_sin_##f##_x2,mathri_f64x2,2); V64(mathri_sin_##f##_x4,mathri_f64x4,4); V64(mathri_sin_##f##_x8,mathri_f64x8,8)
#define C64(f) S64(mathri_cos_##f); V64(mathri_cos_##f##_x2,mathri_f64x2,2); V64(mathri_cos_##f##_x4,mathri_f64x4,4); V64(mathri_cos_##f##_x8,mathri_f64x8,8)
#define TF32(f) S32(mathri_tanf_##f); V32(mathri_tanf_##f##_x4,mathri_f32x4,4); V32(mathri_tanf_##f##_x8,mathri_f32x8,8); V32(mathri_tanf_##f##_x16,mathri_f32x16,16)
#define PF32(g,f) S32(mathri_##g##_##f); V32(mathri_##g##_##f##_x4,mathri_f32x4,4); V32(mathri_##g##_##f##_x8,mathri_f32x8,8); V32(mathri_##g##_##f##_x16,mathri_f32x16,16)
#define PF64(g,f) S64(mathri_##g##_##f); V64(mathri_##g##_##f##_x2,mathri_f64x2,2); V64(mathri_##g##_##f##_x4,mathri_f64x4,4); V64(mathri_##g##_##f##_x8,mathri_f64x8,8)
#define EF32(f) S32(mathri_exp2f_##f); V32(mathri_exp2f_##f##_x4,mathri_f32x4,4); V32(mathri_exp2f_##f##_x8,mathri_f32x8,8); V32(mathri_exp2f_##f##_x16,mathri_f32x16,16)
#define XF32(f) S32(mathri_expf_##f); V32(mathri_expf_##f##_x4,mathri_f32x4,4); V32(mathri_expf_##f##_x8,mathri_f32x8,8); V32(mathri_expf_##f##_x16,mathri_f32x16,16)
#define LF32(f) S32(mathri_log2f_##f); V32(mathri_log2f_##f##_x4,mathri_f32x4,4); V32(mathri_log2f_##f##_x8,mathri_f32x8,8); V32(mathri_log2f_##f##_x16,mathri_f32x16,16)
#define E64(f) S64(mathri_exp2_##f); V64(mathri_exp2_##f##_x2,mathri_f64x2,2); V64(mathri_exp2_##f##_x4,mathri_f64x4,4); V64(mathri_exp2_##f##_x8,mathri_f64x8,8)
#define X64(f) S64(mathri_exp_##f); V64(mathri_exp_##f##_x2,mathri_f64x2,2); V64(mathri_exp_##f##_x4,mathri_f64x4,4); V64(mathri_exp_##f##_x8,mathri_f64x8,8)
#define L64(f) S64(mathri_log2_##f); V64(mathri_log2_##f##_x2,mathri_f64x2,2); V64(mathri_log2_##f##_x4,mathri_f64x4,4); V64(mathri_log2_##f##_x8,mathri_f64x8,8)
#define T64(f) S64(mathri_tan_##f); V64(mathri_tan_##f##_x2,mathri_f64x2,2); V64(mathri_tan_##f##_x4,mathri_f64x4,4); V64(mathri_tan_##f##_x8,mathri_f64x8,8)
int main(void){
  srand(1); for(int i=0;i<N;i++){ fi[i]=0x1.921fb6p0f*(2.0f*rand()/(float)RAND_MAX-1.0f); di[i]=0x1.921fb54442d18p0*(2.0*rand()/(double)RAND_MAX-1.0);}
  S32(sinf); S32(cosf); S32(tanf); S32(exp2f); S32(expf); S64(sin); S64(cos); S64(tan); S64(exp2); S64(exp);
#ifdef __APPLE__
  S32(__sinpif); S32(__cospif); S32(__tanpif); S64(__sinpi); S64(__cospi); S64(__tanpi);
#endif
  F32(cr); F32(p0); F32(p0_m32768); F32(p3); F32(p3_m32768); F32(p3_m256); F32(p5_m256); F32(p3_cut256); F32(p3_cut4);
  CF32(cr); CF32(p0); CF32(p0_m32768); CF32(p3); CF32(p3_m32768); CF32(p3_m256); CF32(p5_m256);
  TF32(cr); TF32(p0);
  PF32(sinpif,cr); PF32(sinpif,p0); PF32(cospif,cr); PF32(cospif,p0); PF32(tanpif,cr); PF32(tanpif,p0);
  EF32(cr); EF32(p0);
  XF32(cr); XF32(p0);
  F64(cr); F64(cr_acc); F64(p0); F64(p2); F64(p9); F64(p26); F64(p29_f32);
  C64(cr); C64(cr_acc); C64(p0); C64(p2); C64(p9); C64(p26);
  T64(cr); T64(cr_acc); T64(p0); T64(p2); T64(p10); T64(p27);
#if MATHRI_FMA
  PF32(sinpif,p1); PF32(cospif,p1); PF32(tanpif,p3);
  EF32(p1); XF32(p1);
  PF64(sinpi,cr); PF64(sinpi,p0); PF64(sinpi,p2); PF64(sinpi,p9); PF64(sinpi,p26);
  PF64(cospi,cr); PF64(cospi,p0); PF64(cospi,p2); PF64(cospi,p9); PF64(cospi,p26);
  PF64(tanpi,cr); PF64(tanpi,p0); PF64(tanpi,p2); PF64(tanpi,p10); PF64(tanpi,p27);
  E64(cr); E64(p0); E64(p1);
  X64(cr); X64(p0); X64(p1);
#endif
  for(int i=0;i<N;i++){ fi[i]=fabsf(fi[i]); di[i]=fabs(di[i]); }
  S32(log2f); S64(log2);
  LF32(cr); LF32(p0);
#if MATHRI_FMA
  L64(cr); L64(p0);
#endif
}
