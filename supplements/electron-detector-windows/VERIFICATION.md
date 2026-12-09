# Verification notes

Lean 4.19.0 / Mathlib v4.19.0. Neither proof below contains an admitted step.

    'VibrationLogic.ElectronRobustness.any_pair_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronRobustness.width_ratio_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronWindows.two_slit_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronWindows.two_slit_numeric_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronWindows.slit_sinc_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronWindows.four_slit_polynomial_integral_arithmetic' depends on axioms: [propext,
     Classical.choice,
     Quot.sound]
    'VibrationLogic.ElectronWindows.lower_envelope_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VibrationLogic.ElectronWindows.lower_envelope_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]

Python replay and sensitivity output were checked against the included JSON. Both JavaScript entry points passed syntax checks. The disk-screen results use analytical integration/grid allowances, without formal floating-point rounding enclosure.
