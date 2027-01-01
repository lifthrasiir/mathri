"""The series kernel of the inverse (PF with y*s*c14 in pairs, same coefficients): operation lists for Lean and rounding bounds by box."""
import sys,re; sys.argv=['x','tools/gen/gamma/gammainc64','0','0']; sys.path.insert(0,'tools/gen/gamma/gammainc64')
import ops, ps; from fcb import *; from ps import tab, body
ops.ANYORDER=True
U=2**256; e8=2**200
def two6(a,b): return rof(a,b).push('two',a,b,outs=6)
_run=Abs.run
def run6(c_,ops_,av):
    av=list(av)
    for o in ops_:
        if o[0]!='two': av=_run(c_,[o],av); continue
        a,b=[cst(x[1]) if x[0]=='c' else av[x[1]] for x in o[1:]]; s=c_.addX(a,b); r=c_.rnd(s); J=A(2**1256,0,0,0,1074)
        av=[A(r.e,0,s.e,s.p,r.g),J,J,J,J,A(s.m+r.e,max(s.l-r.e,0),0,s.p,r.g)]+av
    return av
_push=Rec.push
def push(R,op,*a,outs=1):
    if outs<6: return _push(R,op,*a,outs=outs)
    R.ops.append((op,)+tuple(R.ref(x) for x in a)); s=R.cnt; R.cnt+=6; return V(R,s),V(R,s+5)
Rec.push=push
src=body('PF')
T='D t=F(s,F(s16,F(s,r18,r17),F(s8,F(s4,F(s2,F(s,r16,r15),F(s,r14,r13)),F(s2,F(s,r12,r11),F(s,r10,r9))),F(s4,F(s2,F(s,r8,r7),F(s,r6,r5)),F(s2,F(s,r4,r3),F(s,r2,r1))))),r0)'
R1='D r1=y*(F(y8,F(y2,F(y,c[25],c[24]),F(y,c[23],c[22])),F(y4,F(y2,F(y,c[21],c[20]),F(y,c[19],c[18])),F(y2,F(y,c[17],c[16]),F(y,c[15],c[14])))))'
R1n='D r1=y2*(F(y8,F(y2,c[25],F(y,c[24],c[23])),F(y4,F(y2,F(y,c[22],c[21]),F(y,c[20],c[19])),F(y2,F(y,c[18],c[17]),F(y,c[16],c[15])))))'
assert T in src and R1 in src
def build(form,n=185,E=None,sym=False):
    """The operations; with `sym` the environment gives exact polynomials instead (E: s, y, c, F)."""
    b=src[:src.index(T)].replace(R1,R1n); full=b+T
    R=Rec(['s','y']+[f'c{i}' for i in range(n)],form); env=E or {'s':R.inp(0),'y':R.inp(1),'c':[R.inp(2+i) for i in range(n)],'F':F}
    for st in full.split(';'):
        st=st.strip()
        if not st.startswith('D '): continue
        for d in re.split(r',(?=[a-z]+\d*=)',st[2:]):
            v,e=d.split('=',1)
            if v=='y32' or v in('y16',) and not re.search(r'\b%s\b'%v,full.replace(v+'=','').replace('(void)'+v,'').replace('y32=y16*y16','')): continue
            if v in('u1','w1'):
                a,c=e.split('*'); 
                if sym: env[v]=eval(e,env)
                else: env[v],env[v[0]+'2']=prod(eval(a,env),eval(c,env))
                continue
            if v in('u2','w2'): continue
            env[v]=eval(e,env)
    c=env['c']; s,y=env['s'],env['y']
    if sym: return c[0]+env['u1']+env['w1']+c[14]*y*s+env['t']+c[184]
    a,al=prod(y,s); q,ql=prod(a,c[14])
    v,b0=two6(c[0],env['u1']); v,b1=two6(v,env['w1']); v,b2=two6(v,q); v,b3=two6(v,env['t'])
    lo=b3+((b0+b1)+(b2+env['u2'])+(env['w2']+(ql+al*c[14])))+c[184]
    return R,v,lo
def lean(ops_):
    f=lambda a:f'.{a[0]} {a[1]}'
    return '['+', '.join((f'.two ({f(o[1])}) ({f(o[2])})' if o[0]=='two' else '.one (.'+o[0]+' '+' '.join(f'({f(a)})' for a in o[1:])+')') for o in ops_)+']'
if __name__=='__main__':
    Q4=Q(1,4); rows=tab('TF')
    for form in (True,False):
        R,v,lo=build(form); print('fma' if form else 'nofma',len(R.ops),'steps, index',R.cnt-1-v.s,R.cnt-1-lo.s)
        def go(row,M,es,Y,ey,g=200):
            r=run6(Abs(U,0),R.ops,[A(int(M*U)+1,0,int(es*2**203),0,g),A(int(Y*U)+1,0,int(ey*2**203),0,g)]+[cst(w(x)) for x in rows[row][:185]]); a=r[R.cnt-1-v.s]; b=r[R.cnt-1-lo.s]
            return b.e/2**203,a.l/U,a.m/U,b.m/2**207
        for nm,M,es,Y,ey in [('A1',Q4,.125,3*Q4,.5),('A2',Q4,.125,2*Q4,0),('A3',Q4,.125,Q4,0),('B0',3*Q4,0,3*Q4,.5),('B1',3*Q4,0,5*Q(1,8),.5),('B2',3*Q4,0,2*Q4,0),('B3',2*Q4,0,Q4,0),('B4',3*Q4,0,Q4,0)]:
            print('  5',nm,'err %.3f hi %.4f..%.4f lo %.3f/2^49'%go(5,M,es,Y,ey))
        for row in range(5):
            for es,ey in ((1.5,2),(3,4),(5,6),(10,6)): print('  ',row,'s',es,'y',ey,'err %.3f hi %.4f..%.4f lo %.3f/2^49'%go(row,1,es,1,ey))
