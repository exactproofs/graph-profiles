from math import comb as C, factorial as f, prod
from fractions import Fraction as F
from decimal import Decimal as D,getcontext
getcontext().prec=85
def area_from_b(d,s):
 # integral db on 0..1/(s+1), from multipartite counts 
 a=F(0)
 for j in [0,1]:
  k=d-j
  for i in range(k+1):
   a+=F(f(d)*C(s,k)*C(k,i)*(-1)**i*2,s**(k+1)*(i+j+1)*(i+j+2)*(s+1)**(i+j+1))
 return a
def P(d,s):return prod(1-F(i,s) for i in range(1,d-1))
def W(d,s):return P(d,s)*F(s,s+1)**d if s else F(0)
def zeta(j):
 m=200
 x=[1/D(i+1)**j for i in range(m)]
 r=D(0)
 for i in range(m):
  r+=x[0]/(2**(i+1))
  x=[a-b for a,b in zip(x,x[1:])]
 return r/(1-D(2)**(1-j))
z={i:zeta(i) for i in range(2,13)}
N=0
for d in range(3,13):
 for s in range(1,41):
  I=area_from_b(d,s)
  assert I==F(2,(d+1)*(d+2))*(3*(W(d,s)-W(d,s-1))-(d-1)*(d-2)*P(d,s)/s**2)
  N+=1
 coef=[1]
 for k in range(1,d-1):coef=[a-k*b for a,b in zip(coef+[0],[0]+coef)]
 S=sum(a*z[j+2] for j,a in enumerate(coef))
 v=D(d-2)*(1+(d-1)*S)/f(d+2)
 if d<=6 or d==12:print(d, f'{v*2*f(d):.16f}',f'{v:.16f}', f'{2/D(d+2)-v*2*f(d):.16f}')
print('checked arc count',N)
print('d=3,s=2',area_from_b(3,2))
for s in range(1,10):
 for t in range(0,11):
  b=F(t,10);N=s+b;B=s+b**2;k=s+1;T=F(2,7)
  assert B-2*N+k==(1-b)**2
  assert 3*T-N**3/2+3*N*B/2-2*B+N-b*(1-b)**2==3*(T-C(s,3)-C(s,2)*b)
print('HH substitutions',99)
