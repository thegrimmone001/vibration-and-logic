-- SPDX-License-Identifier: MIT
import Lake
open Lake DSL

package vibrationLogic where
  version := v!"0.1.0"
  srcDir := "lean"

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

lean_lib FiniteRingReal
@[default_target] lean_lib VibrationLogic
