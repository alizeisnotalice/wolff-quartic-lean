"""Check the unmodulated test and the algebra of the one-variable identity."""
from collections import defaultdict
from itertools import permutations, product
import sympy as s

beta = s.Symbol('beta', real=True)
I, r = s.I, s.Rational

def fields(coeff):
    col = defaultdict(lambda:[0,0,0])
    def dot(k,l): return sum(x*y for x,y in zip(k,l))
    def norm(k): return s.sqrt(dot(k,k))
    for (k,x),(l,y) in product(coeff.items(),repeat=2):
        p = tuple(a+b for a,b in zip(k,l))
        for j,v in enumerate([norm(k)*norm(l),-dot(k,l),norm(p)*norm(l)-dot(l,l)]):
            col[p][j] += x*y*v
    return col

def means(c):
    col = fields(c)
    sums = [0,0,0]
    for p,(a,b,t) in col.items():
        am,bm,_ = col[tuple(-x for x in p)]
        for j,u in enumerate([t*(bm-am),b*bm,a*am]):
            sums[j] += s.expand(u)
    return sums, s.expand(sums[0]/2+sums[1]/4+sums[2]/12)

d = {(1,0):-I/2,(-1,0):I/2,(0,1):-I*beta/2,(0,-1):I*beta/2}
terms, mean = means(d)
assert s.expand(mean-(3-2*s.sqrt(2))*beta**2/4)==0
print("sin(x)+beta sin(y)")
print("mean T(S-A), S^2, A^2 =",terms)
print("mean q =",mean)
a,b,da,db = s.symbols('a b da db',real=True)
assert s.expand(2*a*(da*b+a*db)+db*(b**2-a**2)
                -(b**2*db+db*a**2+2*b*a*da)) == 0
assert s.expand(-(b**4/3+b**2*a**2)/2+b**4/4+a**4/12-s.re((b+I*a)**4)/12)==0
print("one-variable product rule and reduction to Re((b+ia)^4)/12 checked")
c = { (0,):s.Integer(3), (1,):2+I, (2,):1-I*4, (3,):2*I, (4,):-5+I }
c.update({(-k,):s.conjugate(z) for (k,),z in list(c.items()) if k>0})
assert means(c)[1]==0
print("one-variable example =", means(c)[1])
F,G,S,V,W,t = s.symbols("F G S V W t")
P=(F+t*G)**3 - 3*(S+2*t*V+t**2*W)*(F+t*G)
assert s.expand(-4*s.diff(P,t).subs(t,0) - (12*G*(S-F**2)+24*F*V)) == 0
print("directional derivative identity checked")

# In the original sine coordinates, isolate resonant quadruples carrying
# exactly one factor of s in h_s. The weights here include the factor 1/32.
slope = s.Symbol("s", real=True)
wave = {(1,0):-I/2, (0,1):-I/16, (2,1):-I*slope/32, (-2,1):-I*slope/32}
wave.update({(-i,-j):s.conjugate(z) for (i,j),z in list(wave.items())})
parts, poly = means(wave)
def zero_sum(q):
    return all(sum(coord)==0 for coord in zip(*q))
first = {q for q in product(wave,repeat=4) if zero_sum(q) and sum(abs(v[0])==2 for v in q)==1}
orbit = {q for i,j in product([-1,1],repeat=2)
         for q in permutations(((i,0),(i,0),(0,j),(-2*i,-j)))}
assert first==orbit and len(first)==48
assert {tuple(abs(a+b) for a,b in zip(q[0],q[1])) for q in first}=={(1,1),(2,0)}
coefficient = s.expand(poly).coeff(slope,1)
assert s.expand(coefficient - 3*(s.sqrt(10)-s.sqrt(2)-2)/512)==0
assert coefficient.is_negative
assert s.expand(poly.subs(slope,0)-(3-2*s.sqrt(2))/256)==0
assert s.expand(65536*poly.subs(slope,1) - (1169-2060*s.sqrt(2)+775*s.sqrt(5)-4*s.sqrt(10)))==0
assert s.expand(parts[1].subs(slope,1)).is_rational
assert s.expand(parts[2].subs(slope,1)).coeff(s.sqrt(2))==0
assert s.expand(65536*parts[0].subs(slope,1)/2).coeff(s.sqrt(2))==-2060
print("Ordered linear resonances",len(first))
print("Coefficient of s in Q_per(h_s)",coefficient)
print("Coefficient of sqrt(2) in 65536 times the mean of T(S-A)/2 at s=1",-2060)

# The identity at b = 1 is algebraic once differentiation is justified.
b = s.Symbol("b",positive=True)
m = s.Symbol("m",integer=True,positive=True)
F = s.Function("F")
derivative = s.diff(b**(1-m)*F(1/b),b).subs(b,1)
assert s.simplify(derivative - ((1-m)*F(1)-s.diff(F(b),b).subs(b,1)))==0
print("Dilation derivative identity checked")
