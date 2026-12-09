import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

import Mathlib.Data.Real.Pi.Bounds

namespace VibrationLogic.ElectronWindows

/-- Bounds the integrated two-window probability by an upper envelope for the two
slit sinc factors. The factor 2 is the specified width of the positive window
divided by pi. We order the positive slit widths without loss of generality. -/
theorem two_slit_envelope (W T u v s t : ℝ)
    (hW : 0 < W) (hT : 0 < T) (hhalf : 2*T ≤ W)
    (hu : 0 < u) (huv : u ≤ v) (hWuv : u+v = W)
    (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hs₁ : s ≤ 1)
    (hs : s ≤ T/u) (ht : t ≤ T/v) :
    2*u*v/W*(s+t)^2 ≤ 2*W*T/(W-T) := by
  have hv : 0 < v := hu.trans_le huv
  have hWT : 0 < W-T := by linarith
  have hcoef : 0 ≤ 2*u*v/W := by positivity
  have square_bound (a : ℝ) (ha : s+t ≤ a) :
      2*u*v/W*(s+t)^2 ≤ 2*u*v/W*a^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hs₀ ht₀) ha 2) hcoef
  by_cases h : T ≤ u
  · have hprod : T*(W-T) ≤ u*v := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans huv))]
    calc
      _ ≤ 2*u*v/W*(T/u+T/v)^2 := square_bound _ (add_le_add hs ht)
      _ = 2*W*T^2/(u*v) := by rw [← hWuv]; (field_simp; ring)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (mul_pos hu hv) hWT).2
        convert mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*W*T by positivity) using 1; all_goals ring
  · have hut : u ≤ T := le_of_not_ge h
    have hvT : T ≤ v := by linarith
    have hprod : u*v ≤ T*(W-T) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hvT)]
    have hquot : u/v ≤ T/(W-T) := by
      apply (div_le_div_iff₀ hv hWT).2
      have hvt : W-T ≤ v := by linarith
      exact (mul_le_mul_of_nonneg_right hut hWT.le).trans
        (mul_le_mul_of_nonneg_left hvt hT.le)
    have hterm : u*v+2*T*u+T^2*(u/v) ≤
        T*(W-T)+2*T*T+T^2*(T/(W-T)) := by
      exact add_le_add (add_le_add hprod
        (mul_le_mul_of_nonneg_left hut (by positivity)))
        (mul_le_mul_of_nonneg_left hquot (sq_nonneg _))
    calc
      _ ≤ 2*u*v/W*(1+T/v)^2 := square_bound _ (add_le_add hs₁ ht)
      _ = 2/W*(u*v+2*T*u+T^2*(u/v)) := by (field_simp; ring)
      _ ≤ 2/W*(T*(W-T)+2*T*T+T^2*(T/(W-T))) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = _ := by (field_simp; ring)

theorem two_slit_numeric_cap : (2:ℝ)*(3/10)*(51/400)/((3/10)-(51/400)) < 444/1000 := by
  norm_num

theorem slit_sinc_parameter : 2 / (5*Real.pi) ≤ (51/400 : ℝ) := by
  apply (div_le_iff₀ (by positivity)).2
  linarith [Real.pi_gt_d2]

/-- Exact arithmetic of the even coefficients of the squared lower-envelope
polynomial. The elementary monomial integrals supply 2/(n+1). -/
theorem four_slit_polynomial_integral_arithmetic :
    (449/1000 : ℝ) < (3/5) * (
      (1291180489 / 1536640000) / 1 +
      (-790576756079 / 2710632960000) / 3 +
      (215572876278551 / 6375408721920000) / 5 +
      (-25178911486037881 / 16869331478200320000) / 7 +
      (1452984064250517733 / 59515001455090728960000) / 9 +
      (-1696644755425213 / 19838333818363576320000) / 11 +
      (3138428376721 / 26451111757818101760000) / 13) := by
  norm_num

theorem lower_envelope_nonnegative (t : ℝ) (ht : |t| ≤ 1) :
    0 ≤ 1-((22/7:ℝ)*t/6)^2/2 ∧
    0 ≤ 1-((22/7:ℝ)*t/12)^2/2 ∧
    0 ≤ 1-((22/7:ℝ)*(6+t)*(3/80))^2/6 := by
  have h := abs_le.mp ht
  have ts : t^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith [h.2]) (show 0 ≤ 1+t by linarith [h.1])]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith [sq_nonneg t]

theorem lower_envelope_expansion (t : ℝ) :
    ((1-((22/7:ℝ)*t/6)^2/2) *
     (1-((22/7:ℝ)*t/12)^2/2) *
     (1-((22/7:ℝ)*(6+t)*(3/80))^2/6))^2 =
      (1291180489 / 1536640000) * t^0 +
      (-39131037 / 768320000) * t^1 +
      (-790576756079 / 2710632960000) * t^2 +
      (662461327 / 37647680000) * t^3 +
      (215572876278551 / 6375408721920000) * t^4 +
      (-715857683563 / 354189373440000) * t^5 +
      (-25178911486037881 / 16869331478200320000) * t^6 +
      (163409847805039 / 1874370164244480000) * t^7 +
      (1452984064250517733 / 59515001455090728960000) * t^8 +
      (-275896385480837 / 206649310607953920000) * t^9 +
      (-1696644755425213 / 19838333818363576320000) * t^10 +
      (3138428376721 / 1102129656575754240000) * t^11 +
      (3138428376721 / 26451111757818101760000) * t^12 := by
  ring

#print axioms two_slit_envelope
#print axioms two_slit_numeric_cap
#print axioms slit_sinc_parameter
#print axioms four_slit_polynomial_integral_arithmetic
#print axioms lower_envelope_nonnegative
#print axioms lower_envelope_expansion
end VibrationLogic.ElectronWindows
