# Four paths versus two under a center-leakage constraint

Hugh Galloway · Vibration + Logic technical supplement v0.1

AI assistance was used for mathematical derivation, numerical code, Lean formalization,
and writing. This is a reproducible model benchmark, not peer-reviewed and not an
experiment or a claim of a new physical effect. It is separate from the finite-ring
binding article.

## What was compared

Ideal coherent scalar far-field propagation from disjoint rectangular slits. Both
families have total open width 0.30 within a normalized maximum span of 1. Input
power is normalized to one in the prepared slit modes before the modeled slit losses.
In a far-field angle description q = kL sin(theta), where L is the allowed span.
The paraxial scalar model assumes the selected windows are within its valid range.
Detector windows: [5 pi,7 pi] and [-7 pi,-5 pi]. Center window: [-pi/2,pi/2].
Independent zero-mean Gaussian phase jitter has 30 degrees RMS per path. Each path
independently retains 90–100 percent of its power. Report expected intensities over
the phase noise; worst and best attenuation are over the entire allowed loss box.
Each family must keep the expected center fraction at or below 1% for every such
loss setting. This is not a guarantee for individual jitter realizations.

| Design | Minimum target-window power | Maximum center power |
| --- | ---: | ---: |
| Simple four alternating slits | 33.6922% | 0.9611% |
| Refined four-slit candidate | 33.7679% | 0.9497% |
| Refined two-slit numerical exemplar with variable widths, locations, amplitudes and relative phase | 11.0554% | just below 1% |

The two-slit search is not a proof of the exact optimum. A separate analytical
upper bound for **every** two-slit candidate under these inputs is **27.2%** in the
worst transmission setting. That ceiling is loose but below the four-slit result;
the conclusion does not rely on how well the grid found a two-slit optimum.

An independent [disk/half-plane comparison](disk-comparator.md) analytically eliminates
phase and amplitude gridding at each pair geometry. With quadrature and continuous
grid allowances, it gives a tighter **<11.73%** numerical upper estimate. This result
is separate from the Lean theorem; floating-point rounding is not formally enclosed.

Read the table as percentages of prepared input just before the modeled slit losses,
not all electrons from a laboratory source. At the refined four-slit witness's
all-0.9 worst-target setting, its 33.77% corresponds to about 37.52% of surviving
electrons. For the simple four-slit phase-only witness under uniform illumination of
the full aperture span, 30% reaches the open area before the modeled loss, giving
about 10.11% of upstream flux to the targets. Do not apply that conversion to
arbitrary prepared amplitudes or to an uncharacterized physical mask.

## Why the universal comparison works

For unit pre-loss input, let D be the sum of the individual slit contributions,
without interference, and P the jitter-averaged power. Gaussian relative phase
noise gives eta=exp(-sigma^2) and P=(1-eta)D+eta P_coherent in any window.
For the center window the incoherent contribution (1-eta)D_center is a floor.
For two paths the coherent contribution P_coherent,target is at most 2D_target
by Cauchy–Schwarz. Rectangular slits have |sinc| <=1 in the target windows and
sinc >=0.99 in the central window (use the cosine-integral representation and
cos x >= 1-x^2/2). The target-to-center diagonal ratio is thus at most
4/0.99^2 < 4.1. A requirement on the maximum center leakage includes the
no-loss setting, so these bounds apply at unit transmission. The all-0.9 power
setting is allowed and scales any intensity by 0.9, giving an upper bound on the
worst-setting target power. The Lean file checks the implication of these
model-level inequalities at eta <=0.761 and 1% central leakage. The Fourier
model, Gaussian attenuation formula and experimental assumptions are not formalized.

For the four-slit candidate, the loss-space center quadratic form is positive
semidefinite, so its maximum over the box occurs at a vertex. The target quadratic
form has positive entries in the phase-adjusted basis; its minimum is at all
amplitudes sqrt(0.9). The independent replay checks all center vertices and
recomputes target entries with midpoint-integration error bounds. Sign and
bound margins are large relative to the integration errors. Floating-point
rounding is not independently formalized.

## New calculation: spatial correlation and pointing

The normalized slit positions are used only as model coordinates. With
Cov(δ_i,δ_j) = σ² exp(-(x_i-x_j)²/(2ℓ²)), the pair coherence factor becomes
exp(-σ²(1-exp(-(x_i-x_j)²/(2ℓ²)))). The same refined four-slit layout gives:

| Selected modeled control | Worst target fraction | Highest center fraction |
| --- | ---: | ---: |
| Independent phase jitter | 33.77% | 0.950% |
| Correlation length 0.15 span | 35.99% | 0.318% |
| Correlation length 0.30 span | 38.48% | 0.160% |
| Common-phase limit | 40.83% | 0.073% |
| Independent jitter, fixed pointing shift +π/4 in q | 33.22% | 0.983% |
| Independent jitter, fixed pointing shift +π/2 in q | 31.64% | 1.074% (fails) |

A pointing shift moves the diffraction pattern relative to the detector windows.
A common phase shift does not. These are numerical controls, not a guarantee over
all shifts or covariance models. The center constraint can fail while the target
count is still substantial.

## Reproduce

From the repository root:

    lake env lean lean/RobustWindowCap.lean
    lake env lean lean/ElectronWindows.lean
    cd supplements/electron-detector-windows
    python3 replay.py
    python3 sensitivity.py
    node search.cjs
    node disk-geometry-screen.cjs 1000

Python and Node scripts use the standard library/runtime only. The disk screen is
slower than the replay. See [verification notes](VERIFICATION.md). The refined pair
quoted in the table was independently integrated at 40,000 quadrature points; the
more conservative pair in replay.py is farther from the center-constraint boundary.
The dependence on physics assumptions is documented, not formalized end to end.

## Prior work and feedback

See [electron phase gratings](https://doi.org/10.1088/1367-2630/16/9/093039),
[controlled electron double-slit diffraction](https://doi.org/10.1088/1367-2630/15/3/033018),
and [Fourier concentration](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x).
This is a benchmark for the stated windows and constraints, not a priority claim.
Replication and counterexamples are welcome in [Issues](https://github.com/thegrimmone001/vibration-and-logic/issues)
or via [vibrationlogic@hughgalloway.com](mailto:vibrationlogic@hughgalloway.com).

The Lean sources are within the repository's [existing MIT scope](../../LICENSE-SCOPE.md).
The supporting write-up, numerical results, and non-Lean scripts are not included
in that MIT grant.
