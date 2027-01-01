# Temme's polynomial, both forms: python ps.py S fma|nofma cell
import sys,re; S0=sys.argv[1]; sys.path.insert(0,S0)
from ops import *; import json,math
form,c=sys.argv[2]=="fma",int(sys.argv[3]) if len(sys.argv)>3 else 0
src=open(S0+'/coef.c').read()
def tab(nm):
    b=src[src.index('static const D '+nm+'['):]; b=b[b.index('{')+1:b.index('};')]
    return [[float.fromhex(x) for x in re.findall(r'-?0x[0-9a-f.]+p[+-]\d+',r)] for r in b.split('},')]
def body(nm):
    b=src[src.index('void '+nm+'('):]; b=b[b.index('{')+1:b.index('}')]; return b
def kernel(nm,row,form):
    n=len(row); R=Rec(['s','y']+[f'c{i}' for i in range(n)],form)
    env={'s':R.inp(0),'y':R.inp(1),'c':[R.inp(2+i) for i in range(n)],'F':F}
    for st in body(nm).split(';'):
        st=st.strip()
        if not st.startswith('D '): continue
        if 'v0,l0' in st: break
        for d in re.split(r',(?=[a-z]+\d*=)',st[2:]):
            v,e=d.split('=',1)
            if v in('y32','s16') and not re.search(r'\b%s\b'%v,body(nm).replace(v+'=','').replace('(void)'+v,'')): continue
            if v in('u1','w1'):
                a,b=e.split('*'); env[v],env[v[0]+'2']=prod(eval(a,env),eval(b,env)); continue
            if v in('u2','w2'): continue
            env[v]=eval(e,env)
    return R,env
if __name__=='__main__':
    row=tab('TS')[c]; print(len(row)); co=row[:189]
    R,e=kernel('PS',co,form)
    v0,l0=two(e['c'][0],e['u1']); v,l=two(v0,e['t']); lo=l+(l0+e['u2'])+e['c'][188]
    # inputs
    import struct; U=2**256
    w=lambda x:struct.unpack('<Q',struct.pack('<d',x))[0]
    g=lambda x:int(x*2**60)*2**196
    s=A(g(1.0)+1,0,int(2**-52.4*2**100)*2**156,0,1074); y=A(g([.476,.476,.476,.601][c]),0,int(2**-54.*2**100)*2**156,0,1074)
    r=Abs(2**256,0).run(R.ops,[s,y]+[cst(w(x)) for x in co])
    n=lambda a:r[R.cnt-1-a.s]
    L=lambda x:math.log2(x/2**256) if x else -999
    for nm,a in (('t',e['t']),('v0',v0),('l0',l0),('hi',v),('l',l),('lo',lo)): z=n(a); print(nm,'m %.5g l %.5g'%(z.m/U,z.l/U),'e 2^%.2f'%L(z.e))
    print(len(R.ops),'operations')
