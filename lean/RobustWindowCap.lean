import Mathlib.Tactic

namespace VibrationLogic.ElectronRobustness

/-- The algebraic implication of diagonal/coherence bounds in a two-path model.
The correspondence of Dcenter, Dtarget, Pcenter and Ptarget to physical
integrals is not a hypothesis-free theorem of this file. -/
theorem any_pair_cap (η dc dt pc pt : ℝ)
    (hη₀ : 0 ≤ η) (hη : η ≤ 761/1000) (hdc : 0 ≤ dc)
    (hc : (1-η)*dc ≤ pc) (hbudget : pc ≤ 1/100)
    (hd : dt ≤ (41/10)*dc) (ht : pt ≤ (1+η)*dt) :
    (9/10)*pt < 272/1000 := by
  have dc0 : (239/1000:ℝ)*dc ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right (show (239/1000:ℝ) ≤ 1-η by linarith) hdc).trans
      (hc.trans hbudget)
  have dcap : dc ≤ (10/239:ℝ) := by linarith
  have dc1 : (41/10:ℝ)*dc ≤ (41/10)*(10/239) :=
    mul_le_mul_of_nonneg_left dcap (by norm_num)
  have hpt : pt ≤ (1761/1000:ℝ)*((41/10)*(10/239)) := by
    apply ht.trans
    refine (mul_le_mul_of_nonneg_left (hd.trans dc1) (by linarith : 0 ≤ 1+η)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hpt (by norm_num)).trans_lt (by norm_num)

/-- Rational enclosure for the coefficient weighting the noninterfering
leakage of a rectangular slit in the specified windows. -/
theorem width_ratio_arithmetic : (4:ℝ)/(99/100)^2 < 41/10 := by norm_num

#print axioms any_pair_cap
#print axioms width_ratio_arithmetic
end VibrationLogic.ElectronRobustness
