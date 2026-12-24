"""Exact endpoint certificate and independent rational model of Algorithm 8."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import isqrt
from pathlib import Path
import csv
import sys


def rn(t,p):
    if not t:
        return F(0)
    k=abs(t.numerator).bit_length()-t.denominator.bit_length()
    k-=abs(t)<F(2)**k
    h=F(2)**(k+1-p)
    return round(t/h)*h


def floorsqrt(t):
    return isqrt(t.numerator//t.denominator)


def root(x,p):
    # Binary search by integer square root, then compare x to a squared midpoint.
    step=F(2,2**p)
    k=floorsqrt(x/step**2)
    gap=x-((k+F(1,2))*step)**2
    assert gap!=0
    return (k+(gap>0))*step


def winner(p):
    u=F(1,2**p)
    return 1+6*u, u-6*u*u, 1+7*u/2-6*u*u


def evaluate(x,a,p):
    u=F(1,2**p)
    assert 1<=x<4 and rn(x,p)==x and rn(a,p)==a and rn(x+a,p)==x
    s=root(x,p)
    e=rn(x-s*s,p)
    r=rn(e+a,p)
    b=rn(r/(2*s),p)
    h=rn(s+b,p)
    l=rn(b-rn(h-s,p),p)
    assert e==x-s*s and h+l==s+b
    X,A,Z=winner(p)
    assert (1-2*u*u)**2 <= (h+l)**2/(x+a) <= Z**2/(X+A)
    assert ((h+l)**2*(X+A)==Z**2*(x+a)) == ((x,a)==(X,A))
    return s,e,r,b,h,l


def small(p):
    # Finite proof. Exclude high words by enclosing every real low in one box.
    N=2**p
    u=F(1,N)
    g=u*u
    X,A,Z=winner(p)
    target=Z**2/(X+A)
    cut=F(4095,2000) if p==5 else F(5,2)
    assert target>(1+cut*g)**2
    keep=[]
    excluded=[]
    for i in range(N):
        x=1+2*i*u if i<N//2 else 4*i*u
        s=root(x,p)
        e=x-s*s
        B=u if x<2 else 2*u
        D=u if x==2 else B
        L=F(floorsqrt((x-D)*4096**2),4096)
        U=F(floorsqrt((x+B)*4096**2)+1,4096)
        if (U-F(1,4096))**2==x+B:
            U-=F(1,4096)
        assert 0<L and L*L<=x-D and U*U>=x+B
        R=2 if max(abs(e-D),abs(e+B))<=4*u else 4
        H=int(s!=1)
        val=((max(s-L,U-s)**2/g+R)/(2*s)+H)/L
        if val>=cut:
            keep.append(x)
        else:
            excluded.append((val,x))
    assert keep==[1+6*u,1+10*u] and len(excluded)==N-2
    assert max(excluded)=={5:(F(8514,4159),F(17,16)),6:(F(206728,90725),F(11,8))}[p]
    print("high",p,len(excluded),"max excluded budget",*max(excluded))
    maxima=[]
    for i,x in zip((3,5),keep):
        s=root(x,p)
        e=x-s*s
        assert e>u and s==1+(i-1)*u
        R=int(2*s/u)+4
        entries=[]
        while R*g-2*g-e<u:
            # First admissible low in the rounding cell for r = R*g.
            a=(R-2)*g-e
            assert 0<a<u and rn(a,p)==a
            if R%8:
                a+=F(2)**(a.numerator.bit_length()-a.denominator.bit_length()+1-p)
            if a<u:
                _,_,r,_,h,l=evaluate(x,a,p)
                assert r==R*g
                entries.append((((h+l)**2/(x+a)-1)/g,R,a/g))
                maxima.append(((h+l)**2/(x+a),x,a))
            R+=4
        assert len(entries)=={(5,3):6,(5,5):2,(6,3):14,(6,5):10}[p,i]
        first, second = sorted(entries,reverse=True)[:2]
        assert (first,second[0])=={
            (5,3):((F(2546,621),88,26),F(4496,1247)),
            (5,5):((F(728,229),80,30),F(2692,1371)),
            (6,3):((F(11474,2269),184,58),F(2122,453)),
            (6,5):((F(11392,2395),168,54),F(3352,797))
        }[p,i]
        print("cells",p,i,len(entries),"largest and runner-up",*sorted(entries,reverse=True)[:2])
    assert sorted(maxima)[-1]==(target,X,A)
    assert sum(v==target for v,x,a in maxima)==1


def polynomial_checks():
    # Verify the two polynomial differences identically by interpolation.
    # Degree <= 5. Six distinct rational points suffice.
    polys=[[79,-8441,-58310],[156,-16315,-132722,-456507,-555660]]
    for row in polys:
        assert sum(F(v,128**i) for i,v in enumerate(row))>0
    for k in range(6):
        u=F(k,128)
        s=1+4*u
        t=s+u
        w=2*s+u
        values=[(25-343*u)*(2+17*u)*(1+10*u)-2*(17+8*(1+10*u)),
                (25-343*u)*s*t*w*w-8*w*w*(s+1)-4*(3-18*u)**2]
        for row,value in zip(polys,values):
            assert sum(v*u**(i+1) for i,v in enumerate(row))==value


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    polynomial_checks()
    for p in (5,6):
        small(p)
    for p in range(5,201):
        x,a,Z=winner(p)
        u=F(1,2**p)
        g=u*u
        assert evaluate(x,a,p)==(1+2*u,2*u-4*g,3*u-8*g,3*u/2-6*g,1+4*u,-u/2-6*g)
        assert Z**2-x-a==g*(F(25,4)-42*u+36*g)
        for j in (-2,-1,1,2):
            evaluate(x,a+j*g,p)
        for y in (1+2*u,1+4*u,1+10*u,F(2),4-4*u):
            for low in (a,-a,g,-g,u**9,-u**9):
                evaluate(y,low,p)
        if p in (5,6,7,8,11,24,53):
            # For printing only. Rationalization avoids cancellation.
            with localcontext() as ctx:
                ctx.prec=55
                Q=Z**2/(x+a)
                q=Decimal(Q.numerator)/Decimal(Q.denominator)
                print("coefficient",p,format((q-1)*4**p/(1+q.sqrt()),".18f"))
    if len(sys.argv)==2:
        lines=Path(sys.argv[1]).read_text().splitlines()
        assert len(lines)==7
        for p,n,line in zip(range(5,9),(5632,26624,122880,557056),lines):
            assert line==f"grid {p} {n} {8*(1<<p)} 1"
            print(line)
        with Path(__file__).with_name("vectors.csv").open() as f:
            rows=list(csv.reader(f))
        assert len(rows)==3
        x,a,_=winner(53)
        for j,row,line in zip((0,1,-1),rows,lines[4:]):
            tag,*words=line.split()
            assert tag=="pair" and len(words)==8
            args=tuple(F(float.fromhex(w)) for w in row)
            assert args==(x,a+j*F(1,2**106))
            assert tuple(F(float.fromhex(w)) for w in words)==args+evaluate(*args,53)
            print(line)
    print("All requested checks passed.")


if __name__=="__main__":
    main()
