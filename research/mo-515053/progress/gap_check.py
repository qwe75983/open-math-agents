"""Exact coefficient and interpolation checks, separate from the Lean proofs.
Python with SymPy. Run without -O. Does not certify the asymptotic theorem.
"""
import math
import sympy as s
from sympy.polys.rings import ring


def expansion():
    R,x,y,c = ring('x,y,c',s.QQ)
    z=R.zero
    for j in range(7):
        E=(64*z-80-80*y+x*(-48*z**2+44*z-1+(44*z+10)*y-y*y)
            +x**2*(12*z**3-6*z**2+(-6*z**2+4*z-2)*y-2*y*y)
            +x**3*(-z**4-2*z**2*y+c*y*y))
        z -= R.from_dict({m:a for m,a in E.items() if m[0]==j and m[1]<=2})/64
    I=(1280-12348*x)*z**2+55600*z-71500+(9975*x-73500)*y
    J=((-16384+664228*x-733329*x**2)*z**2+(3361760*x-2903696)*z+
        3655220-4273841*x+(111969*x**2-4884165*x+3680820)*y)
    for V,r,h,a,b,k in [(I,3,2,-s.Rational(3003,256),-s.Rational(38145,4),2000),
                          (J,6,3,-s.Rational(46189,65536),-s.Rational(4619329,16),-25600)]:
        assert V[(r,0,0)]==a and V[(h,1,0)]==b and V[(0,2,0)]==k
        for i,j,l in V:
            if j==0 and i<=r: assert i==r and l==0
            if j==1 and i<=h: assert i==h and l==0
            if j==2 and i==0: assert l==0
        print('first terms',r,a,h,b,k)
    assert -s.Rational(3003,256)*(-25600)==300300


def construction(d):
    # lambda_j = M! / product(j-k, k in S except j) / oddpart(d!)
    M=4*d+2
    S=[j for j in range(M+1) if j%4!=3]
    fac=math.factorial(d)
    odd=fac//(fac & -fac)
    weights=[]
    for j in S:
        den=odd*math.prod(j-k for k in S if j!=k)
        v,r=divmod(math.factorial(M),den)
        assert r==0
        weights.append(v)
    for k in range(3*d+3):
        moment=sum(v*j**k for j,v in zip(S,weights))
        assert moment==(math.factorial(M)//odd if k==3*d+2 else 0)
    p=s.Symbol('p')
    U=s.Poly(p+1,p)
    V=s.Poly(p-1,p)
    basis=[(U**i * V**(d-i)).as_expr().expand() for i in range(d+1)]
    rows=[]
    for k in range(3):
        H=[sum(v*j**k*basis[j//4] for j,v in zip(S,weights) if j%4==r)
            for r in range(3)]
        rows.append([sum(H), 2*(H[2]-H[0]), H[0]-H[1]+H[2]])
    A=s.Matrix(rows)
    # Work in ZZ[p] for the 3-by-3 determinant
    det=s.Poly(A.to_DM().det().as_expr(),p)
    assert det.eval(-1)!=0 and det.degree()<=2
    print('d',d,'moments',3*d+2,'degree',det.degree(),
          'primitive determinant',det.primitive()[1].as_expr())


def joint(m):
    # Optional independent finite sieve. Not needed for the general proof.
    v=set()
    for p in range(m//2+1):
        for q in range(m//2+1):
            for g in range(m):
                n=4*p*q-g
                a,b=p*q,p*p+q*q
                R=-4*a*a+4*a*b*n+4*a*n**3+12*a*n-b*b-6*b*n*n-2*b-n**4-2*n*n+51
                if R%m: continue
                t=p*p
                I=4*(320*t-3087)*g*g+55600*p*g*q-71500*q*q+9975-73500*t
                J=((-16384*t*t+664228*t-733329)*g*g+(3361760-2903696*t)*p*g*q
                   +(3655220*t-4273841)*q*q+111969-4884165*t+3680820*t*t)
                v.add((I%m,J%m))
    return v


def finite():
    B=1100000
    # In the balanced case I = 3 mod 32 follows from the earlier cubic gap proof.
    L=[(i,j) for i in range(3-32*(B//64+1),B//2+1,32) if abs(i)<=B//2
       for j in range(-2-8*((B//abs(i)-2)//8),B//abs(i)+1,8)]
    assert all(i%32==3 and j%8==6 and abs(i*j)<=B for i,j in L)
    print('balanced extra sieve',len(L))
    for m in [9,25,7,11,13,17,19,23,29,31]:
        V=joint(m)
        L=[(i,j) for i,j in L if (i%m,j%m) in V]
        print('modulo',m,'left',len(L))
    assert not L


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    expansion()
    for d in [7,8,9,10,15,20,30]:
        construction(d)
    finite()
