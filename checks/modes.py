"""Recompute ordered-pair coefficients for the literal sine roof, using SymPy."""
from collections import defaultdict
import platform
import sympy as s

Q, I = s.Rational, s.I
modes = {(1, 0): -I/2, (0, 1): -I/16, (2, 1): -I/32, (-2, 1): -I/32}
modes.update({(-k,-l): s.conjugate(c) for (k,l),c in list(modes.items())})
def length(k):
    return s.sqrt(sum(i*i for i in k))
def dot(k,l):
    return sum(i*j for i,j in zip(k,l))
def add(k,l):
    return tuple(i+j for i,j in zip(k,l))

A,S,T = (defaultdict(int) for _ in range(3))
for k, ck in modes.items():
    for l, cl in modes.items():
        p,w = add(k,l),ck*cl
        A[p] += w*length(k)*length(l)
        S[p] -= w*dot(k,l)
        T[p] += w*(length(p)*length(l)-dot(l,l))
total = defaultdict(int)
for (i,j) in A:
    p,n = (i,j),(-i,-j)
    v = T[p]*(S[n]-A[n])/2 + S[p]*S[n]/4 + A[p]*A[n]/12
    total[abs(i),abs(j)] += s.expand(v)
cubic = sum(ck*length(k)*(3*S[-k[0],-k[1]]-A[-k[0],-k[1]]) for k,ck in modes.items())
want = (1169+775*s.sqrt(5)-2060*s.sqrt(2)-4*s.sqrt(10))/65536
assert s.expand(sum(total.values())-want)==0 and s.expand(cubic)==0
print("Python",platform.python_version(),"SymPy",s.__version__)
print("absolute-frequency classes; contribution in units of 1/65536")
for p,v in sorted(total.items()):
    print(p, s.expand(65536*v))
print("cubic =", cubic, "; quartic =", want)
