/* The inputs of tests/bench_table.c and what the libraries' functions make of them, for
   tools/libm_accuracy.py, which compares these with the exact values. Built like the `libs` builds of
   tools/bench_table.sh.
     bench_accuracy             the functions, one per line: name, bits, parts of the argument, 1 if there is an integer n, complex
     bench_accuracy FUNC DOM    one function on domain DOM (0 typical, 1 log-uniform), in binary: the
                                arrays of the inputs (then n), then for each library and each mode RN, RD,
                                RU, RZ the arrays of the results (two for a complex function)
     bench_accuracy FUNC DOM l  the libraries of that output, one per line: library, name */
#ifndef MATHRI_BENCH_LIBS
#define MATHRI_BENCH_LIBS
#endif
#define main bench_main
#include "bench_table.c"
#undef main
#include <fenv.h>

#define GET(T,X,O) do{ T *a=X[0],*b=X[1]; T _Complex z; \
    for(int i=0;i<NA;i++){ if(p->kind==COMPLEX){ \
        T _Complex u=CX(T,X[0][i],X[1][i]); \
        if(p->args==1) z=((T _Complex(*)(T _Complex))p->fn)(u); \
        else z=((T _Complex(*)(T _Complex,T _Complex))p->fn)(u,CX(T,X[2][i],X[3][i])); \
        memcpy(&O[0][i],&z,sizeof(T)); memcpy(&O[1][i],(char*)&z+sizeof(T),sizeof(T)); } \
      else O[0][i]=p->args==1 ? ((T(*)(T))p->fn)(a[i]) : p->args==2 ? ((T(*)(T,T))p->fn)(a[i],b[i]) : ((T(*)(T,int64_t))p->fn)(a[i],xn[i]); } \
  }while(0)
static void put(const void *p, size_t n){ if(fwrite(p,n,NA,stdout)!=NA) exit(1); }

int main(int argc, char **argv){
#ifdef MATHRI_BENCH_GSL
  gsl_set_error_handler_off();
#endif
  static const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
  int dom=argc>2?atoi(argv[2]):0, first=1;
  for(size_t k=0;k<LEN(libs);k++){ const prog *p=&libs[k];
    int parts=p->kind==COMPLEX?2:1, w=p->bits/8;
    if(argc<3){ int seen=0; for(size_t j=0;j<k;j++) seen|=!strcmp(libs[j].func,p->func);
      if(!seen) printf("%s\t%d\t%d\t%d\t%d\n",p->func,p->bits,parts*(p->args==2?2:1),p->args==3,parts==2);
      continue; }
    if(strcmp(p->func,argv[1]) || (dom==LOGU && p->max_abs!=0)) continue;
    if(argc>3){ printf("%s\t%s\n",p->lib,p->name); continue; }
    if(first){ first=0; inputs(p,dom);
      for(int j=0;j<nparts;j++) put(w==4?(void*)x32[j]:(void*)x64[j],w);
      if(ints) put(xn,8); }
    for(int m=0;m<4;m++){ fesetround(modes[m]);
      if(w==4) GET(float,x32,o32); else GET(double,x64,o64);
      fesetround(FE_TONEAREST);
      for(int j=0;j<parts;j++) put(w==4?(void*)o32[j]:(void*)o64[j],w); } }
  return 0;
}
