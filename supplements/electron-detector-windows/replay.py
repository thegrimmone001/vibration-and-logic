"""Reproduce the reported window integrals with Python 3's standard library."""
from itertools import product
from math import pi, sqrt, sin, cos, exp
import json

SIGMA=pi/6
ETA=exp(-SIGMA**2)
LOW=sqrt(.9)
N=8192

def sinc(x):
    return sin(x)/x if x else 1.

def integrate(lower, upper, x, widths, a, count=N):
    h=(upper-lower)/count
    n=len(x)
    m=[[0.]*n for _ in x]
    for j in range(count):
        q=lower+(j+.5)*h
        val=[aj*sqrt(w/(2*pi))*sinc(q*w/2) for aj,w in zip(a,widths)]
        for i in range(n):
            for j in range(i+1):
                m[i][j]+=val[i]*val[j]*cos(q*(x[i]-x[j]))*(ETA if i!=j else 1.)
    for i in range(n):
        for j in range(i+1):
            m[i][j]*=h*2
            m[j][i]=m[i][j]
    return m

def squared(m,r):
    return sum(v*r[i]*r[j] for i,row in enumerate(m) for j,v in enumerate(row))

def audit(x,w,a):
    assert abs(sum(v*v for v in a)-1)<1e-14
    assert abs(sum(w)-.3)<1e-14
    assert min(xi-wi/2 for xi,wi in zip(x,w))>=-.5
    assert max(xi+wi/2 for xi,wi in zip(x,w))<=.5
    assert all(x[i+1]-x[i] >= (w[i+1]+w[i])/2 for i in range(len(x)-1))
    t=integrate(5*pi,7*pi,x,w,a)
    c=integrate(0,pi/2,x,w,a)
    corner=list(product((LOW,1.),repeat=len(x)))
    # PSD center matrix: exact box maximum occurs at a corner.
    center=max(squared(c,z) for z in corner)
    # Target matrix entrywise positive in these designs, making all-LOW the exact minimizer.
    # Safe entrywise error uses the same envelope as the summed quadratic form;
    # it is deliberately loose compared with the displayed positive margins.
    maxentryerror=(.3/(2*pi))*2*(2*pi)**3/(24*N*N)
    assert min(min(row) for row in t)>maxentryerror
    worst=squared(t,[LOW]*len(x))
    centererr=(.3/(2*pi))*2*(pi/2)**3/(24*N*N)
    return dict(
        center_max=center, center_upper=center+centererr,
        target_min=worst, target_lower=worst-maxentryerror,
        min_target_matrix_entry=min(min(row) for row in t), basis_open_widths=w,
        slit_centers=x, prepared_amplitudes=a
    )

a=.248372
b=.082788
theta=.8296780409572782
u,v=cos(theta)/sqrt(2),sin(theta)/sqrt(2)
d=.1675
w=.05181818181818182
s=.8733333333333333
res={
 "scope": "ideal scalar far field, independent Gaussian phase jitter and bounded slit loss",
 "eta": ETA, "RMS_degrees": 30, "minimum_power_transmission_per_slit": .9,
 "fixed_center_window_cap": .01,
 "four_simple": audit([-.25,-1/12,1/12,.25],[.075]*4,[.5,-.5,.5,-.5]),
 "four_refined": audit([-a,-b,b,a],[.075]*4,[u,-v,v,-u]),
 "two_best_found_with_arbitrary_preparation":audit([-d/2,d/2],[w,.3-w],[sqrt(s),-sqrt(1-s)]),
 "universal_pair_upper_loose": .9*(1+.761)/(1-.761)*4.1*.01
}
assert res["four_refined"]["center_upper"]<.01
assert res["four_refined"]["target_lower"]>res["universal_pair_upper_loose"]
print(json.dumps(res,indent=2))
