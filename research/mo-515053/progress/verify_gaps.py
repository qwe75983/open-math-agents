"""Independent integer verifier for balanced Pell gap certificates. Python >= 3.10.
This checks finite certificates, not Lean proofs. See PellCertificates.md.
"""
import json
from math import gcd, lcm, isqrt
from pathlib import Path
from sys import argv


def require(flag, *payload):
    if not flag:
        raise ArithmeticError(payload)


def symbol(a, m):
    """Jacobi via quadratic reciprocity."""
    require(m > 0 and m % 2 == 1, a, m)
    s = 1
    a %= m
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                s = -s
        if m % 4 == a % 4 == 3:
            s = -s
        a, m = m % a, a
    return s if m == 1 else 0


def seeds(u):
    v = u+1
    K = (u*v)**2 + u*v + 1
    # x=0 would imply v | K, impossible. The inverse step decreases y
    # while v*y² > (2u+1)² K.
    pairs = set()
    for y in range(1, 1+isqrt((2*u+1)**2*K//v)):
        n, rem = divmod(v*y*y-K, u)
        if rem == 0 and n > 0:
            x = isqrt(n)
            if x*x == n:
                pairs.add((x,y))
    return pairs


def filter_period(u, x, y, m, multiple):
    # Generate admissible sums of squares directly from the two signed sums.
    v = u+1
    left = {(i*i+(u-i)**2) % m for i in range(m)}
    right = {(i*i+(v-i)**2) % m for i in range(m)}
    a,b = x%m,y%m
    ok = []
    length = 0
    while True:
        if a in left and b in right:
            ok.append(length)
        a,b = ((u+v)*a+2*v*b)%m,(2*u*a+(u+v)*b)%m
        length += 1
        if (a,b) == (x%m,y%m):
            break
        require(length < m*m, 'local period',x,y,m)
    allowed = [j for j in ok if j % gcd(length,multiple) == 0]
    return lcm(multiple, gcd(length,*allowed)) if allowed else 0


def power(u, exponent, modulus):
    """Compute (p,q) for (2u+1 + 2 sqrt(D))^exponent modulo modulus."""
    D = u*(u+1)
    p,q = 1,0
    for bit in bin(exponent)[2:]:
        p,q = (p*p+D*q*q)%modulus,(2*p*q)%modulus
        if bit == '1':
            p,q = ((2*u+1)*p+2*D*q)%modulus,(2*p+(2*u+1)*q)%modulus
    return p,q


def rows(u,x,y,mode,l,h,period):
    v = u+1
    D = u*v
    require(h >= 2 and l % 2 and l > 0 and period > 0, 'index',u,x,l,h)
    if mode in (0,1):
        test = (-2*x-u*u, -2*y-v*v)[mode]
        modulus = 4*abs(test)

        def pair(p,q):
            return (symbol(test,p) == -1,)*2
    else:
        require(mode in (2,3), 'mode', mode)
        c,d = ((2*v*y,u*u),(2*u*x,v*v))[mode-2]
        g = gcd(c,d)
        require(D*D % g == 0, 'g',g)
        c,d = c//g,d//g
        m,k = c*c-D*d*d,c*c+D*d*d
        f = d & -d
        require(m != 0 and (c*2**h) % (2*f) == 0, '2-adic', c,d,h)
        require(m < 0 or m*4**h > d*d, 'sign',m,d,h)
        # A prime of k dividing D also divides c, so L has the
        # fixed residue base there. Move those factors to the left side.
        while gcd(k,D)>1:
            common = gcd(k,D)
            k //= common
            m *= common
        modulus = 8*f*k

        def pair(p,q):
            result = []
            for sign in (1, -1):
                e = sign if l%4 == 1 else -sign
                s = -1 if e==1 and m<0 else 1
                L0,rem = divmod(s*(c*q-e*d*p), f)
                base = -s*e*(d//f)
                odd = abs(m)//(abs(m) & -abs(m))
                base += odd*((L0-base)*pow(odd,-1,8)%8)
                require(rem == 0 and L0%8 == base%8 and L0%2 == 1, 'odd part')
                # The m-part is constant by the half-power argument in the note.
                left = symbol(m,base % (4*abs(m)))
                right = symbol(k,L0 % (4*k))
                result.append(left*right == -1)
            return tuple(result)
    p,q = power(u,l*2**(h-1),modulus)
    seen = {}
    bits = []
    while (p,q) not in seen:
        require(len(bits) < 500000, 'period too large',u,x,mode,l)
        seen[p,q] = len(bits)
        require((p*p-D*q*q-1) % modulus == 0, 'norm')
        bits.append(pair(p,q))
        p,q = (p*p+D*q*q)%modulus,2*p*q%modulus
    offset = seen[p,q]
    size = len(bits)-offset
    require(size%period == 0 and all(b == bits[offset+j%period] for j,b in enumerate(bits[offset:])),
            'bad claimed symbol period', u,x,mode,l,period,offset,size)
    return (offset,period,bits),len(bits)


def verify_seed(u,x,y,moduli,certificate):
    multiple = 1
    for m in moduli:
        multiple = filter_period(u,x,y,m,multiple)
        if multiple == 0:
            require(certificate == 'local','wrong local marker')
            return 0,0
    require(certificate != 'local', 'local check incomplete',u,x)
    require(x == u*u or y == (u+1)**2, 'index zero unresolved',u,x,y)
    mode, checks = certificate
    h = (multiple & -multiple).bit_length()-1
    results = []
    states = 0
    for l,period in checks:
        require(multiple%l == 0, 'multiplier',l,multiple)
        group, count = rows(u,x,y,mode,l,h,period)
        states += count
        results.append(group)
    joint = lcm(*(period for _,period,_ in results)) + max(offset for offset,_,_ in results)
    for j in range(joint):
        for sign in (0,1):
            require(any(bits[j if j<off else off+(j-off)%per][sign] for off,per,bits in results),
                    'uncovered',u,x,y,j,sign)
    return states,joint


def verify(path):
    data = json.loads(path.read_text(encoding='utf-8'))
    lo,hi = data['start'],data['end']
    require(1 <= lo <= hi, 'interval')
    proofs = {(u,x,y):(ms,proof) for u,x,y,ms,proof in data['certificates']}
    expect = {(u,x,y) for u in range(lo,hi+1) for x,y in seeds(u)}
    require(set(proofs)==expect and len(proofs)==len(data['certificates']),
            'missing or duplicate seeds', sorted(expect-set(proofs)))
    count = total = cases = 0
    for u,x,y in sorted(expect):
        a,b = verify_seed(u,x,y,*proofs[u,x,y])
        count += (a==0)
        total += a
        cases += 2*b
    print(f'Checked gaps {lo} through {hi}, {len(expect)} seeds, {count} locally eliminated')
    print(f'Checked {total} states and {cases} joint index/sign cases')


if __name__ == '__main__':
    verify(Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('certificates.json'))

