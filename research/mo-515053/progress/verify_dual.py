"""Rational tests for CenterGap and DualGap. Needs SymPy. Not a proof for arbitrary degrees."""
import sympy as sp
from math import factorial,prod,gcd,lcm
from fractions import Fraction as F
def mul(a,b,n):
 return [sum(a[i]*b[j-i] for i in range(max(0,j+1-len(b)),min(len(a),j+1))) for j in range(n)]
def coeffs(d):
 # Z0, Z_y using truncated rational series up to x^m
 m=(d+2)//2
 a=[];b=[]
 for j in range(m+1):
  a.append(F(0));b.append(F(0))
  h=mul(a,a,j+1);k=mul(a,b,j+1)
  l=mul(h,a,j+1);r=mul(h,b,j+1)
  A=-80 if j==0 else -48*h[j-1]+44*a[j-1]-int(j==1)
  B=-80 if j==0 else -96*k[j-1]+44*b[j-1]+44*a[j-1]+10*int(j==1)
  if j>=2:
   A+=12*l[j-2]-6*h[j-2]
   B+=36*r[j-2]-12*k[j-2]-6*h[j-2]+4*a[j-2]-2*int(j==2)
  if j>=3:
   A-=mul(l,a,j+1)[j-3]
   B-=4*mul(l,b,j+1)[j-3]+2*h[j-3]
  a[-1]=-F(A,64);b[-1]=-F(B,64)
 # f0=P*(4-xZ0), f1=-P*Zy
 return [4]+[-z for z in a],[-z for z in b]
def rows(d):
 M=4*d+2
 S=[j for j in range(M+1) if j%4!=3]
 den=factorial(d)
 odd=den//(den&-den)
 F0,F1=coeffs(d)
 H=mul(F0,F1,len(F1))
 ABC=[[[0]*(d+1) for _ in range(3)] for _ in range(3)]
 for j in S:
  w,rem=divmod(factorial(M),odd*prod(j-k for k in S if j!=k));assert rem==0
  a,r=divmod(j,4)
  base=[1]
  for i in range(d):
   base=mul(base,([1,1] if i<a else [-1,1]),d+1)
  for k in range(3):
   for i,x in enumerate(base):
    for b,y in enumerate([1,2*(r-1),(-1)**r]):
     ABC[k][b][i]+=w*(j-2*d-1)**k*x*y
 for k,(A,B,C) in enumerate(ABC):
  T=[F(0)]*(d+3)
  for i in range(d+1):
   for j in range(len(F1)):
    if i+2>=2*j:T[i+2-2*j]+=2*A[i]*H[j]
    if i+1>=2*j:T[i+1-2*j]+=B[i]*F1[j]
  row=[A,B,C,T]
  for a,col in enumerate(row):
   assert all(v==0 for j,v in enumerate(col) if (j+k+int(a==1))%2)
  D=lcm(*(v.denominator for col in row for v in col))
  G=gcd(*(int(v*D) for col in row for v in col))
  yield [[int(v*D)//G for v in col] for col in row]
def center(d):
 (a,_,b,r),(_,h,_,_),(c,_,e,w)=[[col[0] for col in row] for row in rows(d)]
 D=(a*e-b*c)*h
 E=D+h*((e-c)*r+(a-b)*w)
 return D,E

def centered(d):
    P=sp.Symbol("P")
    def poly(l):
        return sp.Poly.from_list(l[::-1],gens=P,domain=sp.ZZ)
    mat=sp.Matrix([[poly(col).as_expr() for col in row[:3]] for row in rows(d)])
    det0=sp.Poly(mat.to_DM().det().as_expr(),P)
    D,E=center(d)
    assert det0.degree()==0 and det0.eval(0)==D!=0
    assert 5*E*E-260*D*D != 0
    print("center", d, "degree",det0.degree(),"E/D", F(E,D))


def wpower(k,n):
    # coefficients of w^k in 1/P
    c=[F(1)]
    for j in range(n):
        c.append((F(k,2)*c[j]+((j-1)*c[j-1] if j else 0))/(j+1))
    return c


def upper(m):
    D=8*m
    a,b,c=[wpower(k,20*m+2) for k in [1,2,3]]
    mat=[]
    for j in range(1,12*m):
        mat.append(b[j:j+D+1]+a[j:j+D+1])
    for seq in [a,c]:
        for j in range(1,m):
            mat.append([0]*(D+1)+seq[j:j+D+1])
    # polynomial parts determine the remaining three polynomials
    ker=sp.Matrix(mat).nullspace()
    assert len(ker)>=2*m+5
    v=sum((r*(j+1) for j,r in enumerate(ker)),sp.zeros(2*D+2,1))
    A=list(v[:D+1]); B=list(v[D+1:])
    assert any(B)
    def at(H,w,j):
        return sum(H[i]*w[i-j] for i in range(max(0,j),D+1))
    C=[-at(A,b,j)-at(B,a,j) for j in range(D+1)]
    R=[at(B,a,j) for j in range(D+1)]
    S=[at(B,c,j) for j in range(D+1)]
    for j in range(1-12*m,D+1):
        assert at(A,b,j)+at(B,a,j)+(C[j] if j>=0 else 0)==0
        if j>-m:
            assert at(B,a,j)==(R[j] if j>=0 else 0)
            assert at(B,c,j)==(S[j] if j>=0 else 0)
    den=lcm(*(int(sp.denom(v)) for pol in (A,B,C,R,S) for v in pol))
    pols=[[int(v*den) for v in pol] for pol in (A,B,C,R,S)]
    table=[]
    for j in range(7):
        table.append([sum(v*17**i for i,v in enumerate(pol)) for pol in pols])
        updated=[]
        for pol,k in zip(pols,(2,1,0,0,-2)):
            # T_(j+1) = ((P^2-1)*T_j' - (k/2 + 2*j*P)*T_j)/(j+1)
            q=[0]*(len(pol)+1)
            for i,v in enumerate(pol):
                q[i+1]+=(i-2*j)*v
                q[i]-=F(k,2)*v
                if i:q[i-1]-=i*v
            updated.append([F(v)/(j+1) for v in q])
        pols=updated
        assert all((v*8**(j+1)).denominator==1 for pol in pols for v in pol)
    W=sp.Matrix(table)
    assert W.rank()==W[:,[0,2,3,4]].rank()+1
    print("dual",m,"degree",D,"kernel dimension",len(ker),"rank at 17",W.rank())


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for d in (7,8,9,15,20,30): centered(d)
    for m in (1,2,3,4,5): upper(m)
