-- SPDX-License-Identifier: MIT
import FiniteRingReal

/-! The all-size finite-ring theorem corresponding to Theorem 1 in the paper. -/
namespace VibrationLogic

open FiniteRingReal Set

def D (ell a : ℝ) : Prop := dimer a * Real.exp (ell*a) = 1
def T (ell q : ℝ) : Prop := trimer q * Real.exp (ell*q) = 1

lemma dimer_pos {x : ℝ} (hx : 1 < x) : 0 < dimer x :=
  ratio_pos 1 x (by norm_num) hx

lemma trimer_pos {x : ℝ} (hx : 2 < x) : 0 < trimer x :=
  mul_pos (ratio_pos 2 x (by norm_num) hx) (ratio_pos 1 x (by norm_num) (by linarith))

lemma trimer_lt_dimer {x : ℝ} (hx : 2 < x) : trimer x < dimer x := by
  change ((x-2)/(x+2)) * dimer x < dimer x
  have h : (x-2)/(x+2) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  simpa using mul_lt_mul_of_pos_right h (dimer_pos (by linarith : 1 < x))

lemma dimer_continuous (b : ℝ) : ContinuousOn (dimer : ℝ → ℝ) (Icc 1 b) := by
  unfold dimer
  apply (continuous_id.sub continuous_const).continuousOn.div
    (continuous_id.add continuous_const).continuousOn
  intro x hx
  have := hx.1
  change x + 1 ≠ 0
  linarith

lemma trimer_continuous (b : ℝ) : ContinuousOn (trimer : ℝ → ℝ) (Icc 2 b) := by
  unfold trimer
  apply ContinuousOn.mul
  · apply (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn
    intro x hx
    have := hx.1
    change x + 2 ≠ 0
    linarith
  · apply (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn
    intro x hx
    have := hx.1
    change x + 1 ≠ 0
    linarith

lemma root_exists (ell c : ℝ) (he : 0 < ell) (hc : c < 4) (f : ℝ → ℝ)
    (hfc : f c = 0) (hf4 : 1/5 ≤ f 4)
    (hm : StrictMonoOn f (Ioi c))
    (hf : ∀ b, ContinuousOn f (Icc c b)) :
    ∃ x, c < x ∧ f x * Real.exp (ell*x) = 1 := by
  let b : ℝ := 4 + 10/ell
  have hb : 4 < b := by dsimp [b]; linarith [div_pos (by norm_num : (0:ℝ)<10) he]
  have hcb : c < b := hc.trans hb
  have hfb : 1/5 ≤ f b := hf4.trans (hm hc hcb hb).le
  have hbx : ell*b = 4*ell + 10 := by dsimp [b]; field_simp
  have hex : 5 ≤ Real.exp (ell*b) := by
    linarith [Real.add_one_le_exp (ell*b)]
  have high : 1 ≤ f b * Real.exp (ell*b) := by
    calc
      1 = (1/5:ℝ)*5 := by norm_num
      _ ≤ _ := mul_le_mul hfb hex (by norm_num) (by linarith)
  have hec : Continuous (fun x : ℝ => Real.exp (ell * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hlow : f c * Real.exp (ell*c) ≤ 1 := by simp [hfc]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hcb.le ((hf b).mul hec.continuousOn) (show 1 ∈ Icc _ _ from ⟨hlow,high⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, eq⟩
  intro h
  subst x
  simp [hfc] at eq

theorem dimer_all_sizes {ell : ℝ} (he : 0 < ell) : ∃! a : ℝ, 1 < a ∧ D ell a := by
  obtain ⟨a,ha,hr⟩ := root_exists ell 1 he (by norm_num) dimer (by norm_num [dimer])
    (by norm_num [dimer]) dimer_mono dimer_continuous
  exact ⟨a,⟨ha,hr⟩,fun _ hy => dimer_root_unique he hy.1 ha hy.2 hr⟩

theorem trimer_all_sizes {ell : ℝ} (he : 0 < ell) : ∃! q : ℝ, 2 < q ∧ T ell q := by
  obtain ⟨q,hq,hr⟩ := root_exists ell 2 he (by norm_num) trimer (by norm_num [trimer])
    (by norm_num [trimer]) trimer_mono trimer_continuous
  exact ⟨q,⟨hq,hr⟩,fun _ hy => trimer_root_unique he hy.1 hq hy.2 hr⟩

theorem ordered_roots {ell a q : ℝ} (he : 0 < ell) (_ha : 1 < a) (hq : 2 < q)
    (hd : D ell a) (ht : T ell q) : a < q := by
  by_contra! h
  have ha2 : 2 < a := hq.trans_le h
  have hm := weighted_mono 2 ell he trimer trimer_mono (fun _ hx => trimer_pos hx)
  have hh : trimer q * Real.exp (ell*q) ≤ trimer a * Real.exp (ell*a) :=
    hm.monotoneOn hq ha2 h
  have hlt := mul_lt_mul_of_pos_right (trimer_lt_dimer ha2) (Real.exp_pos (ell*a))
  unfold D at hd
  unfold T at ht
  linarith

theorem positive_gap {ell a q : ℝ} (he : 0 < ell) (ha : 1 < a) (hq : 2 < q)
    (hd : D ell a) (ht : T ell q) : 0 < q^2 - a^2 := by
  have h := ordered_roots he ha hq hd ht
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < q+a by linarith)]

theorem parity_forbidden (z : ℂ) (p q eta : ℂ) (h : z = eta*p*q*z)
    (hs : eta*p*q = -1) : z = 0 := by
  rw [hs] at h
  linear_combination (1/2 : ℂ) * h

lemma root_unweight {v s : ℝ} (h : v * Real.exp s = 1) :
    v = Real.exp (-s) := by
  rw [Real.exp_neg, ← one_div]
  exact (eq_div_iff (Real.exp_pos s).ne').2 h

theorem large_ring_bound {ell a q : ℝ} (he : 1 ≤ ell) (ha : 1 < a) (hq : 2 < q)
    (hd : D ell a) (ht : T ell q) :
    |(q^2-a^2)-3| ≤ 9 * Real.exp (-ell) + 108 * Real.exp (-2*ell) := by
  have he0 : 0 < ell := by linarith
  have ha2 : a < 2 := by
    by_contra! h
    have hm := weighted_mono 1 ell he0 dimer dimer_mono (fun _ hx => dimer_pos hx)
    have k := hm.monotoneOn (show (1:ℝ)<2 by norm_num) ha h
    change dimer (2:ℝ) * Real.exp (ell*2) ≤ dimer a * Real.exp (ell*a) at k
    have e := Real.add_one_lt_exp (show ell*2 ≠ 0 by positivity)
    unfold D at hd
    rw [hd] at k
    norm_num [dimer] at k
    linarith
  have hq4 : q < 4 := by
    by_contra! h
    have hm := weighted_mono 2 ell he0 trimer trimer_mono (fun _ hx => trimer_pos hx)
    have k := hm.monotoneOn (show (2:ℝ)<4 by norm_num) hq h
    change trimer (4:ℝ) * Real.exp (ell*4) ≤ trimer q * Real.exp (ell*q) at k
    have e := Real.add_one_lt_exp (show ell*4 ≠ 0 by positivity)
    unfold T at ht
    rw [ht] at k
    norm_num [trimer] at k
    linarith
  have da := root_unweight hd
  have dq := root_unweight ht
  have hda : a-1 = (a+1)*Real.exp (-(ell*a)) := by
    unfold dimer at da
    have h := (div_eq_iff (show a+1 ≠ 0 by linarith)).1 da
    simpa [mul_comm] using h
  have hqrat : 0 < (q+1)/(q-1) := div_pos (by linarith) (by linarith)
  have hqrat' : (q+1)/(q-1) ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hdq : q-2 = ((q+2)*((q+1)/(q-1)))*Real.exp (-(ell*q)) := by
    unfold trimer at dq
    field_simp [show q-1 ≠ 0 by linarith, show q+1 ≠ 0 by linarith, show q+2 ≠ 0 by linarith] at dq ⊢
    nlinarith only [dq]
  have ela : Real.exp (-(ell*a)) ≤ Real.exp (-ell) := Real.exp_le_exp.mpr (by nlinarith [mul_pos he0 (show 0 < a-1 by linarith)])
  have elq : Real.exp (-(ell*q)) ≤ Real.exp (-2*ell) := Real.exp_le_exp.mpr (by nlinarith [mul_pos he0 (show 0 < q-2 by linarith)])
  have ae : a-1 ≤ 3*Real.exp (-ell) := by
    rw [hda]
    exact mul_le_mul (by linarith) ela (Real.exp_pos _).le (by norm_num)
  have qe : q-2 ≤ 18*Real.exp (-2*ell) := by
    rw [hdq]
    apply mul_le_mul _ elq (Real.exp_pos _).le (by norm_num)
    calc
      _ ≤ (6:ℝ)*3 := mul_le_mul (by linarith) hqrat' hqrat.le (by norm_num)
      _ = 18 := by norm_num
  have asq : a^2-1 ≤ 9*Real.exp (-ell) := by
    calc
      _ = (a+1)*(a-1) := by ring
      _ ≤ 3*(3*Real.exp (-ell)) := mul_le_mul (by linarith) ae (by linarith) (by norm_num)
      _ = _ := by ring
  have qsq : q^2-4 ≤ 108*Real.exp (-2*ell) := by
    calc
      _ = (q+2)*(q-2) := by ring
      _ ≤ 6*(18*Real.exp (-2*ell)) := mul_le_mul (by linarith) qe (by linarith) (by norm_num)
      _ = _ := by ring
  calc
    |(q^2-a^2)-3| = |(q^2-4)-(a^2-1)| := by ring_nf
    _ ≤ |q^2-4| + |a^2-1| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (by nlinarith [sq_nonneg (q-2)] : 0 ≤ q^2-4),
        abs_of_nonneg (by nlinarith [sq_nonneg (a-1)] : 0 ≤ a^2-1)]
      linarith

#print axioms large_ring_bound
#print axioms dimer_all_sizes
#print axioms trimer_all_sizes
#print axioms positive_gap
#print axioms parity_forbidden

end VibrationLogic
