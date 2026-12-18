#!/usr/bin/env python3
"""Independent exact rational checks for both routing case tables."""
from fractions import Fraction as F
from math import isqrt
from random import Random


def parameters(temporary):
    return tuple(map(F, ('91/2000','181/4000','179/200','5/4','8/9','2','159/200')
                          if temporary else
                         ('23/500','459/10000','447/500','1187/1000','8/9','4','100/127')))


def certificate(temporary):
    e,e0,alpha,beta,theta,L,gamma=parameters(temporary)
    w=4*e
    z=1-theta
    tau=beta-alpha
    eta=gamma-F(3,4)
    d=F(0) if temporary else tau*(w+z)**2/(4*z*(L-1))
    U=lambda u:1+u/z
    assert 0<eta<e0<e
    assert 0<theta<alpha<1+w<beta<alpha*L
    assert theta*L>1+w and w*U(w)<1
    assert 1-gamma*beta>0
    active=[(1-gamma*alpha)*(alpha*(1-u/theta)-d)+(u-1)/4
            for u in (F(0),w)]
    assert min(active)>0

    def minimum(s,T,j,carry):
        assert theta/s>=4*j
        K=(s-1)*(theta/s-4*j)
        C=theta*(1-1/s)+T
        P=4*j+carry+C
        V=C/z
        assert V>0
        return K-w*P-(P-w*V)**2/(4*V)

    bounds=[minimum(beta,tau,eta,d)]
    if temporary:
        bounds += [minimum(s,F(0),e0,F(0)) for s in (beta,L)]
    else:
        bounds += [minimum(L,tau,eta,d),
                   e0-(F(1,4)+4*e0)*d-eta,
                   1+(beta-1)/w-2*(d+tau*U(w))]
    assert min(bounds)>0
    print(("temporary" if temporary else "permanent"),
          f"ratio={1/gamma}, active margins={active}, other margins={bounds}")


def ge_root_at_grid(i,N,A,B,D,sgn):
    """Whether i/N is <= (-B ± sqrt(D))/(2A), with A>0."""
    h=2*A*i+B*N
    d=D*N*N
    if sgn==1:
        return h<=0 or h*h<=d
    return h<=0 and h*h>=d


def check_roots(seed=42):
    r=Random(seed)
    n=0
    for _ in range(1000):
        A=r.randint(1,100); B=r.randint(-1000,1000); C=r.randint(-1000,1000)
        D=B*B-4*A*C
        if D<0:
            continue
        N=2**r.randrange(21)
        x=D*N*N
        k=isqrt(x)
        for sgn,i in ((1,(-B*N+k)//(2*A)),
                      (-1,(-B*N-k-(k*k<x))//(2*A))):
            assert ge_root_at_grid(i,N,A,B,D,sgn)
            assert not ge_root_at_grid(i+1,N,A,B,D,sgn)
            n+=1
    print(f"{n} exact dyadic square-root floor checks.")


if __name__ == '__main__':
    certificate(False)
    certificate(True)
    check_roots()
