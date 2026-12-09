# Vibration + Logic
### A Lean-verified finite-ring benchmark for two- and three-body binding

[Read the manuscript (PDF)](paper/VibrationLogic.pdf) · [LaTeX source](paper/VibrationLogic.tex) · [Lean proofs](lean/) · [Verification log](lean/lean-verification.txt)

**Public draft v0.1 for technical review.** It has not been submitted to a journal or peer reviewed. AI assistance was used to draft the manuscript and develop the Lean code. Lean checked the formal results listed below.

## What is proved

Starting from two scalar Bethe equations for the attractive one-dimensional contact model, Lean checks that the dimer and trimer roots exist and are unique for every positive ring size. It checks positivity of the dimer-plus-free-particle reference gap, an explicit large-ring error bound, exact intervals for six ring sizes, and an algebraic parity cancellation rule. For eight binding lengths, the dimensionless gap is strictly between 2.99866980 and 2.99866981.

Lean does not check the derivation or completeness of the Bethe spectrum, the paper's sharper asymptotic expansion, or the proposed connection to the relativistic Schwinger model. The reference gap is not a proof of a relativistic trimer or a claim about the nature of reality.

## Reproduce the Lean check

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root:

```sh
lake exe cache get Mathlib/Data/Complex/Exponential.lean Mathlib/Topology/Order/IntermediateValue.lean Mathlib/Tactic.lean
lake build
```

The project pins Lean 4.19.0 and Mathlib v4.19.0 in its toolchain and dependency lockfile. The verification log records the kernel-checked theorem statements' axiom dependencies.

## Technical supplements

- [Electron detector windows: four paths versus two](supplements/electron-detector-windows/README.md). A separate modeled benchmark with replay scripts, Lean-checked inequalities, and phase-noise and transmission sensitivity. It does not change the finite-ring manuscript or what that proof establishes.

## Technical feedback

For private reviewer feedback, email [vibrationlogic@hughgalloway.com](mailto:vibrationlogic@hughgalloway.com).

Specific corrections and replication reports are welcome in [GitHub Issues](https://github.com/thegrimmone001/vibration-and-logic/issues). In particular: does the manuscript distinguish the finite-ring energy reference clearly enough from an infinite-volume scattering threshold? Is there a prior result that already gives the same all-ring-size comparison? If a Lean check fails, include the toolchain version, command, and error.

## License

The Lean proof source and its build configuration are under the [MIT license](LICENSE) ([scope](LICENSE-SCOPE.md)). The [manuscript and its source](paper/RIGHTS.md) are excluded. Mathlib and other dependencies retain their own licenses.
