import Lake
open Lake DSL
package vibrationLogic
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"
lean_lib FiniteRingReal
@[default_target] lean_lib VibrationLogic
