# Numerical method: tighter pair comparator

The pair amplitude search can be eliminated. For normalized complex pair amplitudes define
x=2Re(conj(a1)a2), z=|a1|^2-|a2|^2. These fill the real unit disk. For any real symmetric
window matrix M the objective is (M11+M22)/2 + M12*x+(M11-M22)*z/2. All four loss-box
corners of the center constraint give linear half-planes in this same disk. The
center condition at corners suffices by positive semidefiniteness. The worst-case
target is no greater than 0.9 times the unit-transmission target (the all-0.9 power
corner is admissible), so its maximum under those half-planes is a safe upper bound.
The linear objective reaches a support point of the disk, a disk/line intersection,
or an intersection of two lines; the implementation checks all of them.

For continuous slit geometry, use w1=W sin^2 u, w2=W cos^2 u, u in [0,pi/4], where
W=0.3 and center separation d in [0.15,0.85]. Equal-right/left windows make
translation immaterial. With b(q) the slit basis vector, use
||b|| <= sqrt(W/2pi), ||db/du|| <= sqrt(W/2pi)*(1+qW/4),
and ||db/dd|| <= sqrt(W/2pi)*q/2 for positive q. These follow from |sinc|<=1,
|sinc'|<=1/2 and the positions +/-d/2. Multiplying the basis by any unit input
vector, phase factors or the allowed losses does not increase these estimates.
The squared-amplitude derivative is bounded by twice the product of the basis
and derivative norms. Integrate over each mirrored window and enlarge the sampled
center cap and target by the corresponding half-grid allowances. Midpoint
quadrature adds <= (W/(2pi))*2*bandwidth^3/(24*Nq^2) per symmetric window, since
the support span is 1 (recenter its midpoint without changing probability).
No validated interval floating-point arithmetic or new Lean certificate was
performed: this is a guarded numerical enclosure with analytical discretization
allowances, separate from the already Lean-checked loose 27.2% bound.

500 x 500 geometry intervals: upper 12.3842004% pre-loss input.
1000 x 1000 geometry intervals: upper 11.72357135% pre-loss input.
A separate 40,000-node check measures a feasible pair around 11.0554% at a
0.99999% worst center; the less boundary-sensitive 11.0389%
pair is a safer witness. The four-slit modeled result is unchanged (>33.76%).
Ratios above are relative to prepared slit-mode input before the modeled losses,
not to all electrons in a real source beam. For the all-0.9 loss case, dividing
by 0.9 gives conditional fractions of the transmitted flux; absolute source beam
throughput still depends on illumination, mask blocking, and preparation.
An equal common phase has no effect; the 30 degree jitter in this model is
independent per path. No measurement or priority claim.
