"""Exact finite checks, not evidence for an asymptotic lower bound."""
from math import isqrt

def replay(N=1_000_000):
    phi=list(range(N+1))
    primes=[]
    for p in range(2,N+1):
        if phi[p]==p:
            primes.append(p)
            for m in range(p,N+1,p):
                phi[m]-=phi[m]//p
    powers=set()
    for p in primes:
        q=p*p
        while q<=N:
            powers.add(q)
            q*=p
    F=[0]*(N+1)
    E=0
    mixed=0
    maximum=0
    max_input=2
    for n in range(2,N+1):
        E+=n in powers
        k=isqrt(n-2)+1
        if phi[n]+1!=n:
            t=phi[n]+1
            assert 2<=t<n
            F[n]=F[t]+1
            if n not in powers:
                assert t<=(k-1)**2+1,(n,t,k)
                mixed+=1
        assert F[n]<=k+E,(n,F[n],k,E)
        if F[n]>maximum:
            maximum,max_input=F[n],n
    # Positive and sharp mixed control; prime-square falsifier.
    assert phi[10]+1==(isqrt(10-2))**2+1==5
    assert phi[25]+1>(isqrt(25-2))**2+1
    # Adjacent perturbation: mixed 24 passes; square 25 fails.
    assert phi[24]+1<=(isqrt(24-2))**2+1
    assert 24 not in powers and 25 in powers
    # Boundary and prime fixed points.
    assert F[2]==F[3]==0 and F[4]==1
    # Heuristic null: max F/sqrt(n) among the top half is merely data.
    from math import sqrt
    observed=max((F[n]/sqrt(n),n) for n in range(N//2,N+1))
    print(dict(N=N,mixed_checks=mixed,prime_power_exceptions=len(powers),
               maximum_F=maximum,first_max_input=max_input,
               upper_half_max_ratio=observed))
    print("positive, falsifier, boundary, perturbation, heuristic-null: passed")

if __name__=="__main__": replay()
