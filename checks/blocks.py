"""Compute the three integer-weighted Fourier columns from the eight modes."""
import sympy as s
from itertools import product
from collections import defaultdict
modes={(1,0):16,(0,1):2,(2,1):-1,(2,-1):-1}
modes.update({(-x,-y):a for (x,y),a in modes.copy().items()})
def dot(k,l):
    return k[0]*l[0]+k[1]*l[1]
def length(k):
    return s.sqrt(dot(k,k))
cols=defaultdict(lambda:[0,0,0])
for (k,a),(l,b) in product(modes.items(),repeat=2):
    p=(k[0]+l[0],k[1]+l[1])
    for j,x in enumerate((length(k)*length(l),-dot(k,l),length(p)*length(l)-dot(l,l))):
        cols[p][j]+=a*b*x
total=0
print("p | multiplicity | A | S | T | contribution incl. multiplicity")
for (i,j),(A,S,T) in sorted(cols.items()):
    assert cols[abs(i),abs(j)]==[A,S,T]
    if min(i,j)<0: continue
    d=2**((i>0)+(j>0))
    V=s.expand(d*(6*T*(S-A)+3*S*S+A*A))
    total+=V
    print((i,j),d,A,S,T,V,sep=' | ')
assert s.expand(total-224448+395520*s.sqrt(2)-148800*s.sqrt(5)+768*s.sqrt(10))==0
assert 1414**2<2000000 and 2237**2>5000000 and 3162**2<10000000
assert 1169000+775*2237-2060*1414-4*3162 == -22813 < -16000
print("sum =",total)
print("mean =",s.expand(total/(12*32**4)))
