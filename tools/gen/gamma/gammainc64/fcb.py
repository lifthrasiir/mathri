# rounding budgets of the polynomials PC, PF: python fcb.py S ey
import sys,math; S0=sys.argv[1]; ey=float(sys.argv[2]); G=int(sys.argv[3]); sys.argv=['x',S0,'fma','0']; sys.path.insert(0,S0)
import ops; from ops import *; from ps import tab,kernel; import struct
from fractions import Fraction as Q
U=2**256; w=lambda x:struct.unpack('<Q',struct.pack('<d',x))[0]
def tail(R,e,co,n):
    c0=e['c'][0]; a,b=two(c0,e['u1']); c,d=two(a,e['w1']); v,l=two(c,e['t'])
    return a,b,c,d,v,l
if __name__=='__main__':
  ops.ANYORDER=True
  for nm,k,cells in (('PF',185,range(6)),('PC',223,range(6))):
    for c in cells:
        row=tab('T'+nm[1])[c]; co=row[:k]
        for form in (True,False):
            R,e=kernel(nm,co,form); a,b,c1,d,v,l=tail(R,e,co,k); lo=l+(d+(b+(e['u2']+e['w2'])))+e['c'][k-1]
            r=Abs(2**256,0).run(R.ops,[A(U+1,0,10*2**203,0,G),A(U+1,0,int(ey*2**203),0,G)]+[cst(w(x)) for x in co])
            h,l_=r[R.cnt-1-v.s],r[R.cnt-1-lo.s]
            print(nm,c,form,'hi %.4f..%.4f err %.3f u, relative to low %.3f'%(h.l/U,h.m/U,l_.e/2**203,l_.e/2**203/(h.l/U) if h.l else 0))
