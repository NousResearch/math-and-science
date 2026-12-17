"""Independent scalar and finite-matrix checks. Python 3.10+; no -O."""
from fractions import Fraction as F
from itertools import product
if not __debug__: raise RuntimeError('enable assertions')
# Exact real quadratic fields, represented by rational pairs a + b*sqrt(k).
class Quad:
 def __init__(self,a,b=0):self.a,self.b=F(a),F(b)
 def __add__(self,x):
  if not isinstance(x,Quad):x=Quad(x)
  return Quad(self.a+x.a,self.b+x.b)
 def __neg__(self):return Quad(-self.a,-self.b)
 def __sub__(self,x):return self+(-x)
 def __rsub__(self,x):return -self+x
 def __mul__(self,x):
  if not isinstance(x,Quad):x=Quad(x)
  return Quad(self.a*x.a+k*self.b*x.b,self.a*x.b+self.b*x.a)
 def __pow__(self,e):
  assert e==2;return self*self
 def __eq__(self,x):z=self-x;return z.a==z.b==0
 def __gt__(self,x):
  z=self-x;a,b=z.a,z.b
  if b==0:return a>0
  return (a>=0 or k*b*b>a*a) if b>0 else (a>0 and a*a>k*b*b)
 __rmul__=__mul__;__radd__=__add__
for m in range(2,7):
 k=m*m+2*m-1;s=Quad(0,1);t=(s-(m-1))*F(1,2);u=m-1+t*t
 assert t>0 and 1-t>0 and u+(m-1+t)**2==m*m+m-1
 assert u-(m-F(1,m+1))==F(m-1,m+1)*(1-t)**2
 assert (1-t)*(m+1+s)==1
 if m==3:assert u==F(13,2)-s and F(2759,1000)-u>0
 if m==4:assert u==11-F(3,2)*s and F(3807,1000)-u>0
k=34;y=Quad(-8,2);x=(18-4*y)*F(1,6);h=y*F(1,8)
assert 6*x+4*y+16==34 and 2*x>1 and 4-y>0 and y>0 and 48*x==2*y*y
assert 2-(2-4*h)**2==(1+h)*4*(4-y) and 4*(4-y)==Quad(48,-8)
assert F(271,200)-4*(4-y)>0 and F(94*2048,67*2113)>F(271,200)
# The fixed state, unnormalized numerator and two independent bounds.
assert F(17,4384)<F(2,411)
idx=list(product(range(2),range(3)))
def proj(v,i,j):return v.get(i,0)*v.get(j,0)
def pt(M,i,j):return M((i[0],j[1]),(j[0],i[1]))
u,w,b={(0,0):1,(0,2):4,(1,1):1},{(1,2):16},{(0,1):1,(1,0):-1}
def R(i,j):return proj(u,i,j)+proj(w,i,j)
def Y(i,j):return F(proj({(0,1):33,(1,0):-32},i,j),2048)
terms=[(1,{(0,0):1,(0,2):4}),(1,{(1,1):1}),(F(1,2048),{(0,1):31,(1,0):32}),(1,{(0,1):F(1,4),(1,2):16})]
for i,j in product(idx,repeat=2):assert pt(R,i,j)+Y(i,j)==sum(c*proj(v,i,j) for c,v in terms)
assert sum(R(i,i) for i in idx)==274 and sum(Y(i,i) for i in idx)==F(2113,2048)
a=F(3,14);v={(0,0):1,(1,1):1,(0,2):-2*a}
def H(i,j):return pt(lambda p,q:proj(v,p,q),i,j)+proj(b,i,j)
assert sum(H(i,j)*pt(R,j,i) for i,j in product(idx,repeat=2))==-F(94,49)
assert 1+8*a*a==F(67,49)
print('Exact scalar and matrix checks passed.')

# Algebra of the antisymmetric coefficient check. In the (e00,w) basis,
# Gram diag(1,r), the partial transpose is [[1-r*x*x,r*x],[x,0]].
# Every difference tested below is a polynomial of degree <= 5 per
# variable. Evaluation on a 6 by 6 rational grid verifies identities,
# not just particular states, by successive univariate interpolation.
for r,x in product(range(1,7),[F(i,20) for i in range(1,7)]):
 a=r*x; b=-1; eig=-r*x*x; norm=a*a+r*b*b
 assert (1-r*x*x)*a+r*x*b==eig*a and x*a==eig*b
 assert 1+eig==1-r*x*x and 1*eig==-r*x*x
 assert (a+r*b)**2*(1+r*x*x)==norm*r*(1-x)**2
 assert r*(1-x)**2-(1+r*x*x)-(r-1)*(1+r*x*x)==-2*r*x-r*(r-1)*x*x
print('Antisymmetric coefficient identities passed.')
