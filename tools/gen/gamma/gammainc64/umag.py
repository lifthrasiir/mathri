# umag.py CELL OUT: the center and the radius of a cell's `s` over its square (t, z in [-2, 2])
import sys; src,out=sys.argv[1:3]
r2=7359186146747302452
q=open(src,encoding='utf-8').read(); i=q.index('  s := [['); s=eval(q[i+7:q.index(']]',i)+2])
# monomials in z (|z|<=2) and t -> pmag of T-basis: use 2cos basis: z^k -> sums
from math import comb
def E(row):  # monomial -> basis C_k (C_0=1, C_k=z^k+z^-k for z=x+1/x)
    o=[0]*len(row)
    for k,a in enumerate(row):
        for j in range(k//2+1):
            m=k-2*j; o[m]+=a*comb(k,j)
    return o
M=[E(r) for r in s]; n=max(map(len,M)); M=[r+[0]*(n-len(r)) for r in M]
cols=[E([M[i][j] for i in range(len(M))]) for j in range(n)]
tot=sum(abs(cols[j][i])*(1 if i==0 else 2)*(1 if j==0 else 2) for j in range(n) for i in range(len(M)) if (i,j)!=(0,0))
import math; ctr=-cols[0][0]*r2; open(out,'w').write(f'{ctr} {tot*r2}')
print('centre',cols[0][0]*r2/2**150,'radius',tot*r2/2**150)
