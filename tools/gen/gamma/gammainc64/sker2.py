# Lean certificates of Temme's polynomial on cell c, both forms
import sys; S0=sys.argv[1]; row_=int(sys.argv[2]); c=row_ if row_!=3 else 3; ACT=eval(sys.argv[5]); UM=sys.argv[6]; out=sys.argv[3]; E90=int(sys.argv[4]); sys.argv=['x',S0,'fma',str(c)]; sys.path.insert(0,S0)
from ops import *; from ps import tab,kernel; import struct,math
from fractions import Fraction as Q
U=2**256; w=lambda x:struct.unpack('<Q',struct.pack('<d',x))[0]
row=tab('TS')[c]; co=row[:189]; sg,ta=Q(row[189]),Q(row[190])
A0,B0,i=ACT; al,be,N=[(4,7,30)]*3+[(0,3,10)] if False else ([(4,7,30)]*3+[(0,3,10)])[c]
def lin(p,q):   # p + q v over a common denominator
    d=math.lcm(p.denominator,q.denominator); g=math.gcd(math.gcd(int(p*d),int(q*d)),d); return int(p*d)//g,int(q*d)//g,d//g
s0,s1=sg*Q(A0,2**i)+ta,sg*Q(B0,2**i); y0,y1=Q(al,N)-(0 if c==3 else Q(1,8)),Q(be,N)
sm=abs(s0)+2*abs(s1); ym=abs(y0)+2*abs(y1); print('s <=',float(sm),'y <=',float(ym),'sigma',float(sg),'tau',float(ta))
As=lin(s0,s1); Ay=lin(y0,y1)
cs=lambda e:int(e*U)
avs=A(2**256+1,0,10*2**(256-53),0,1074)
f_=4 if c==3 else 2
cwb=[Q(3,5) if c==3 else Q(1,3)+Q(1,8), Q(201,401) if c==3 else Q(201,401)-Q(1,8), Q(3,5)-(0 if c==3 else Q(1,8))]   # |y| for x<=a, x<=3.01a, x<=4a
if c!=3: cwb[1]=max(cwb[1],Q(1,8))
Ys=[int(e*U)+1 for e in cwb]; Fs=[25,13+f_,6+f_]; u=1784 if c==3 else 1606
OPS=[]; o=[f'def tco : List ℕ := [{", ".join(str(w(x)) for x in co)}]\n']
up=lambda x:((x>>190)+1)<<190
ix={}; hh=[0,0,0]; certs={}
for form in (True,False):
    R,e=kernel('PS',co,form); v0,l0=two(e['c'][0],e['u1']); v,l=two(v0,e['t']); lo=l+(l0+e['u2'])+e['c'][188]
    f='F' if form else 'N'
    ih,il=R.cnt-1-v.s,R.cnt-1-lo.s; ix[f]=(ih,il)
    OPS.append(f'def tos{f} : List SL.Op := {lean(R.ops)}\n')
    o.append(f'theorem tos{f}_poly : polyOK tos{f} [syS, syY] tco {ih} {il} ⟨{As[0]}, {As[1]}, {As[2]}, {Ay[0]}, {Ay[1]}, {Ay[2]}, 32, 14⟩ 150 (Cheb.pmap (Cheb.rsc rt2pi) cell.s) {E90} = true := by decide +kernel\n')
    for k,(Y,ff) in enumerate(zip(Ys,Fs)):
        avy=A(Y,0,ff*2**200,0,200); D=Abs(2**256,0)
        r=D.run(R.ops,[avs,avy]+[cst(w(x)) for x in co]); h,l_=r[ih],r[il]
        e_=up(l_.e); tot=e_+E90*2**166+2**192; hn=-(-tot*10000//2**203); hh[k]=max(hh[k],hn)
        print(f,'LMF'[k],len(R.ops),'ops; hi in [%.4f,%.4f], rounding %.4f, sum %.4f'%(h.l/U,h.m/U,l_.e/2**203,hn/1e4))
        o.append(f'theorem tos{f}_rnd{k} : rndOK ⟨2 ^ 256, 0⟩ tos{f} [{avs.lean()}, {avy.lean()}] tco {ih} {il} {up(h.m)} {h.l>>200<<200} {up(l_.m+l_.e)} {e_} = true := by decide +kernel\n')
        certs[f,k]=f'⟨{up(h.m)}, {h.l>>200<<200}, {up(l_.m+l_.e)}, {e_}, {E90}, tos{f}_rnd{k}, tos{f}_poly, by decide +kernel, by decide +kernel⟩'
ctr,rad=(int(x) for x in open(UM).read().split())
o.append(f'def sb : Sb := ⟨{As[0]}, {As[1]}, {As[2]}, {Ay[0]}, {Ay[1]}, {Ay[2]}, 32, 14⟩\n')
o.append(f'def prog : TemProg := ⟨fun b => if b then tosF else tosN, tco, fun b => if b then {ix["F"][0]} else {ix["N"][0]}, fun b => if b then {ix["F"][1]} else {ix["N"][1]}, SL.word {w(float(sg))}, SL.word {w(float(ta))}, SL.word {w(1.0 if c==3 else .875)}⟩\n')
o.append(f'private theorem cert_r : ∃ c r : ℕ, Cheb.pmag (Cheb.pE (Cheb.padd (Cheb.pmap (Cheb.rsc rt2pi) cell.s) [[(c : Int)]])) ≤ r ∧ 8701 * 2 ^ 150 + 100000 * r ≤ 100000 * c ∧ 10000 * (c + r) + 2 ^ 101 ≤ {u} * 2 ^ 150 ∧ {u} ≤ 1800 :=\n  ⟨{ctr}, {rad}, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩\n')
for k,n in enumerate('LMF'):
    o.append(f'theorem cert{n} (b : Bool) : TemCert cell (prog.os b) prog.co (prog.i b) (prog.j b) sb {Ys[k]} {Fs[k] if k==0 else f"({[13,6][k-1]} + {f_})"} {hh[k]} {u} := by\n  cases b\n  · exact ⟨{certs["N",k]}, cert_r⟩\n  · exact ⟨{certs["F",k]}, cert_r⟩\n')
print('Ys',Ys,'h',hh,'u',u,'f',f_)
open(out,'w',encoding='utf-8',newline='\n').write('\n'.join(o)); open(out+'.ops','w',encoding='utf-8',newline='\n').write('\n'.join(OPS))
