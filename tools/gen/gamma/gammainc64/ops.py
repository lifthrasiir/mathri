# record a C kernel as SL operations; a copy of absRun; symbolic value
import re
from fractions import Fraction as Q
class Rec:
    def __init__(R,inputs,fma):
        R.names=list(inputs); R.n=len(R.names); R.ops=[]; R.fma=fma     # value id: position from the earliest; inputs ids n-1..0 (list is latest first)
        R.cnt=len(inputs)
    def inp(R,i): return V(R,R.cnt0(i))
    def cnt0(R,i): return R.n-1-i     # input i of the list (latest first) -> serial number
    def ref(R,a):
        if isinstance(a,V):
            k=R.cnt-1-a.s; return ('n' if a.neg else 'v',k)
        import struct
        return ('c',struct.unpack('<Q',struct.pack('<d',float(a)))[0])
    def push(R,op,*a,outs=1):
        R.ops.append((op,)+tuple(R.ref(x) for x in a)); s=R.cnt; R.cnt+=outs
        return V(R,s) if outs==1 else (V(R,s),V(R,s+1))
class V:
    def __init__(v,R,s,neg=False): v.R=R; v.s=s; v.neg=neg
    def __neg__(v): return V(v.R,v.s,not v.neg)
    def __mul__(v,w): return v.R.push('mul',v,w)
    def __rmul__(v,w): return v.R.push('mul',w,v)
    def __add__(v,w): return v.R.push('add',v,w)
    def __radd__(v,w): return v.R.push('add',w,v)
    def __sub__(v,w): return v.R.push('sub',v,w)
    def __rsub__(v,w): return v.R.push('sub',w,v)
    def __truediv__(v,w): return v.R.push('div',v,w)
    def __rtruediv__(v,w): return v.R.push('div',w,v)
def rof(*a):
    for x in a:
        if isinstance(x,V): return x.R
def F(a,b,c):
    R=rof(a,b,c); return R.push('fma',a,b,c) if R.fma else a*b+c
def two(a,b): return rof(a,b).push('sum2',a,b,outs=2)          # hi, lo
def prod(a,b): R=rof(a,b); return R.push('prod2' if R.fma else 'dek2',a,b,outs=2)
def lean(ops):
    f=lambda a:f'.{a[0]} {a[1]}'
    return '[' + ', '.join('.'+o[0]+' '+' '.join(f'({f(a)})' for a in o[1:]) for o in ops)+']'
# ---- absRun
def up(n,k): return (n+(1<<k)-1)>>k
class A:
    def __init__(a,m,l,e,p,g): a.m,a.l,a.e,a.p,a.g=m,l,e,p,g
    def z(a): return a.m==0 and a.e==0
    def lean(a): return f'⟨{a.m}, {a.l}, {a.e}, {a.p}, {a.g}⟩'
from math import gcd
def cst(w):
    if w==0: return A(0,0,0,0,0)
    E=w>>52&2047; M=2**52+w%2**52; t=gcd(M,2**52).bit_length()-1
    return A(up(M<<E,819),(M<<E)>>819,0,0,1075-(E+t))
class Abs:
    def __init__(s,R,L): s.R,s.L=R,L
    def lower(c,q,a):
        if a.p==q: return a
        d=max(a.p-q,0); return A(up(a.m*c.R**d,256*d),0,up(a.e*c.R**d,256*d),q,a.g)
    def com(c,a,b): return b.p if a.z() else a.p if b.z() else min(a.p,b.p)
    def addX(c,a,b):
        q=c.com(a,b); x,y=c.lower(q,a),c.lower(q,b)
        return A(x.m+y.m,max(x.l-y.m,y.l-x.m,0),x.e+y.e,q,max(a.g,b.g))
    def mulX(c,a,b): return A(up(a.m*b.m,256),(a.l*b.l)>>256,up(a.e*(b.m+b.e)+a.m*b.e,256),a.p+b.p,a.g+b.g)
    def divX(c,a,b):
        assert b.p==0 and b.e<b.l,'div'
        return A((a.m<<256)//b.l+1,(a.l<<256)//(b.m+1),((a.e*b.l+a.m*b.e)<<256)//(b.l*(b.l-b.e))+1,a.p,1074)
    def rnd(c,a):
        l=c.lower(0,a)
        if a.z() or (a.g<1074 and (l.m+l.e)<<a.g<=2**309): return A(a.m,a.l,a.e,a.p,min(a.g,1074))
        d=((1<<((a.m+a.e).bit_length()-1))>>53)+2 if a.p==0 else ((a.m+a.e)>>53)+2
        return A(a.m,a.l,a.e+d,a.p,min(a.g,1074))
    def low(c,a): return min(a.g,256+c.L*a.p) if a.e<a.l else a.g
    def split(c,a,r): return [A(r.e,0,a.e,a.p,r.g),A(a.m+r.e,max(a.l-r.e,0),0,a.p,r.g)]
    def run(c,ops,av):
        av=list(av)
        for j,o in enumerate(ops):
            g=[cst(x[1]) if x[0]=='c' else av[x[1]] for x in o[1:]]; k=o[0]
            if k=='mul': r=[c.rnd(c.mulX(*g))]
            elif k in('add','sub'): r=[c.rnd(c.addX(*g))]
            elif k=='fma': r=[c.rnd(c.addX(c.mulX(g[0],g[1]),g[2]))]
            elif k=='div': r=[c.rnd(c.divX(*g))]
            elif k=='sum2':
                a,b=g; q=c.com(a,b); x,y=c.lower(q,a),c.lower(q,b); s=c.addX(a,b)
                if not globals().get('ANYORDER') and not(a.z() or b.z() or y.m+y.e+x.e+1<=x.l): raise Exception(f'op {j}: sum2 order: |a|>={x.l/2**256:.4g} |b|<={y.m/2**256:.4g}')
                r=c.split(s,c.rnd(s))
            else:
                a,b=g; s=c.mulX(a,b)
                if k=='dek2': assert (a.z() or c.low(a)<=484) and (b.z() or c.low(b)<=484),('dek',j,c.low(a),c.low(b))
                r=c.split(s,c.rnd(s))
            av=r+av
        return av
