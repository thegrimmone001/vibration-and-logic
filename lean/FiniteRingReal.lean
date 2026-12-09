-- SPDX-License-Identifier: MIT
import Mathlib.Data.Complex.Exponential
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
Finite-ring dimer/trimer root certificates over the real numbers.
Lean 4.19.0 and Mathlib v4.19.0. Run in that Mathlib project with:
  lake env lean /path/to/FiniteRingReal.lean
The Bethe equations are input (https://arxiv.org/abs/0707.4115);
the exponential bounds, existence of roots, and energy arithmetic are proved here.
-/
namespace FiniteRingReal

open Finset Set
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def part {K : Type*} [Field K] (x : K) : Nat → K
  | 0 => 0
  | n + 1 => part x n + x ^ n / (n.factorial : K)

def upper {K : Type*} [Field K] (x : K) : K :=
  part x 73 + x ^ 73 / ((73 : Nat).factorial : K) * 2

def dimer {K : Type*} [Field K] (a : K) : K := (a - 1) / (a + 1)
def trimer {K : Type*} [Field K] (q : K) : K :=
  ((q - 2) / (q + 2)) * ((q - 1) / (q + 1))

lemma part_eq_sum (x : ℝ) (n : Nat) :
    part x n = ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ) := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part, Finset.sum_range_succ, ih]

@[simp] lemma part_cast (x : ℚ) (n : Nat) :
    ((part x n : ℚ) : ℝ) = part (x : ℝ) n := by
  induction n with
  | zero => simp [part]
  | succ n ih => simp [part, ih]

@[simp] lemma upper_cast (x : ℚ) :
    ((upper x : ℚ) : ℝ) = upper (x : ℝ) := by simp [upper]

@[simp] lemma dimer_cast (x : ℚ) :
    ((dimer x : ℚ) : ℝ) = dimer (x : ℝ) := by simp [dimer]

@[simp] lemma trimer_cast (x : ℚ) :
    ((trimer x : ℚ) : ℝ) = trimer (x : ℝ) := by simp [trimer]

lemma exp_lower (x : ℝ) (hx : 0 ≤ x) : part x 73 ≤ Real.exp x := by
  rw [part_eq_sum]
  exact Real.sum_le_exp_of_nonneg hx 73

lemma exp_upper (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 37) : Real.exp x ≤ upper x := by
  have bound : ‖(x : ℂ)‖ / ((73 : Nat).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    norm_num at *
    linarith
  have h := Complex.exp_bound' (n := 73) bound
  have h' : |Real.exp x - ∑ j ∈ Finset.range 73, x ^ j / (j.factorial : ℝ)| ≤
      x ^ 73 / ((73 : Nat).factorial : ℝ) * 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h
    exact_mod_cast h
  unfold upper
  rw [part_eq_sum]
  linarith [(abs_le.mp h').2, (abs_le.mp h').1]

lemma real_root (ell a b : ℝ) (hab : a ≤ b) (he : 0 < ell) (ha : 0 ≤ a)
    (hsmall : ell * a ≤ 37) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hlo : f a * upper (ell * a) < 1)
    (hhi : 1 < f b * part (ell * b) 73) :
    ∃ x ∈ Icc a b, f x * Real.exp (ell * x) = 1 := by
  have hec : Continuous (fun x : ℝ => Real.exp (ell * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  apply intermediate_value_Icc hab (hf.mul hec.continuousOn)
  exact ⟨(le_of_lt ((mul_le_mul_of_nonneg_left (exp_upper _ (mul_nonneg he.le ha) hsmall) hfa).trans_lt hlo)),
    (le_of_lt (hhi.trans_le (mul_le_mul_of_nonneg_left
      (exp_lower _ (mul_nonneg he.le (ha.trans hab))) hfb)))⟩

structure Bounds where
  ell : ℚ
  aLo : ℚ
  aHi : ℚ
  qLo : ℚ
  qHi : ℚ
  gapLo : ℚ
  gapHi : ℚ

def checks (b : Bounds) : Prop :=
  0 < b.ell ∧ 1 < b.aLo ∧ b.aLo < b.aHi ∧ 2 < b.qLo ∧ b.qLo < b.qHi ∧
  b.ell * b.aLo ≤ 37 ∧ b.ell * b.qLo ≤ 37 ∧
  dimer b.aLo * upper (b.ell * b.aLo) < 1 ∧
  1 < dimer b.aHi * part (b.ell * b.aHi) 73 ∧
  trimer b.qLo * upper (b.ell * b.qLo) < 1 ∧
  1 < trimer b.qHi * part (b.ell * b.qHi) 73 ∧
  0 < b.gapLo ∧
  b.gapLo < b.qLo ^ 2 - b.aHi ^ 2 ∧
  b.qHi ^ 2 - b.aLo ^ 2 < b.gapHi

instance (b : Bounds) : Decidable (checks b) := by unfold checks; infer_instance

def conclusion (b : Bounds) : Prop :=
  ∃ a q : ℝ, a ∈ Icc (b.aLo : ℝ) (b.aHi : ℝ) ∧
    q ∈ Icc (b.qLo : ℝ) (b.qHi : ℝ) ∧
    dimer a * Real.exp ((b.ell : ℝ) * a) = 1 ∧
    trimer q * Real.exp ((b.ell : ℝ) * q) = 1 ∧
    (b.gapLo : ℝ) < q^2 - a^2 ∧ q^2 - a^2 < (b.gapHi : ℝ)

theorem certify (b : Bounds) (h : checks b) : conclusion b := by
  obtain ⟨he, ha, hab, hq, hqr, hs, ht, h1, h2, h3, h4, _, h5, h6⟩ := h
  have he' : (0:ℝ) < b.ell := by exact_mod_cast he
  have ha' : (1:ℝ) < b.aLo := by exact_mod_cast ha
  have hab' : (b.aLo:ℝ) ≤ b.aHi := by exact_mod_cast hab.le
  have hq' : (2:ℝ) < b.qLo := by exact_mod_cast hq
  have hqr' : (b.qLo:ℝ) ≤ b.qHi := by exact_mod_cast hqr.le
  have hs' : (b.ell:ℝ) * b.aLo ≤ 37 := by exact_mod_cast hs
  have ht' : (b.ell:ℝ) * b.qLo ≤ 37 := by exact_mod_cast ht
  have h1' : dimer (b.aLo:ℝ) * upper ((b.ell:ℝ) * b.aLo) < 1 := by
    have hh := (Rat.cast_lt (K := ℝ)).2 h1
    simpa using hh
  have h2' : 1 < dimer (b.aHi:ℝ) * part ((b.ell:ℝ) * b.aHi) 73 := by
    have hh := (Rat.cast_lt (K := ℝ)).2 h2
    simpa using hh
  have h3' : trimer (b.qLo:ℝ) * upper ((b.ell:ℝ) * b.qLo) < 1 := by
    have hh := (Rat.cast_lt (K := ℝ)).2 h3
    simpa using hh
  have h4' : 1 < trimer (b.qHi:ℝ) * part ((b.ell:ℝ) * b.qHi) 73 := by
    have hh := (Rat.cast_lt (K := ℝ)).2 h4
    simpa using hh
  have hd : ∀ x : ℝ, 1 < x → 0 ≤ dimer x := by
    intro x hx
    exact div_nonneg (by linarith) (by linarith)
  have htr : ∀ x : ℝ, 2 < x → 0 ≤ trimer x := by
    intro x hx
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
  have hcd : ContinuousOn (dimer : ℝ → ℝ) (Icc (b.aLo:ℝ) b.aHi) := by
    unfold dimer
    apply (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn
    intro x hx
    have := hx.1
    change x + 1 ≠ 0
    linarith
  have hct : ContinuousOn (trimer : ℝ → ℝ) (Icc (b.qLo:ℝ) b.qHi) := by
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
  obtain ⟨a, ham, har⟩ := real_root _ _ _ hab' he' (by linarith) hs' dimer hcd
    (hd _ ha') (hd _ (ha'.trans_le hab')) h1' h2'
  obtain ⟨q, hqm, hqroot⟩ := real_root _ _ _ hqr' he' (by linarith) ht' trimer hct
    (htr _ hq') (htr _ (hq'.trans_le hqr')) h3' h4'
  have al : (b.aLo:ℝ)^2 ≤ a^2 := pow_le_pow_left₀ (by linarith) ham.1 2
  have ah : a^2 ≤ (b.aHi:ℝ)^2 := pow_le_pow_left₀ (by linarith [ham.1]) ham.2 2
  have ql : (b.qLo:ℝ)^2 ≤ q^2 := pow_le_pow_left₀ (by linarith) hqm.1 2
  have qh : q^2 ≤ (b.qHi:ℝ)^2 := pow_le_pow_left₀ (by linarith [hqm.1]) hqm.2 2
  have h5' : (b.gapLo:ℝ) < (b.qLo:ℝ)^2 - (b.aHi:ℝ)^2 := by exact_mod_cast h5
  have h6' : (b.qHi:ℝ)^2 - (b.aLo:ℝ)^2 < (b.gapHi:ℝ) := by exact_mod_cast h6
  exact ⟨a, q, ham, hqm, har, hqroot, by linarith, by linarith⟩
def ring2 : Bounds := ⟨2,
  11996786402577/10000000000000, 11996786402578/10000000000000,
  21531284092231/10000000000000, 21531284092232/10000000000000,
  319673310/100000000, 319673311/100000000⟩
theorem ring2_certified : checks ring2 := by decide +kernel

def ring4 : Bounds := ⟨4,
  10326690694873/10000000000000, 10326690694874/10000000000000,
  20039558546985/10000000000000, 20039558546986/10000000000000,
  294943366/100000000, 294943367/100000000⟩
theorem ring4_certified : checks ring4 := by decide +kernel

def ring6 : Bounds := ⟨6,
  10048275920112/10000000000000, 10048275920113/10000000000000,
  20000736956908/10000000000000, 20000736956909/10000000000000,
  299061629/100000000, 299061630/100000000⟩
theorem ring6_certified : checks ring6 := by decide +kernel

def ring8 : Bounds := ⟨8,
  10006675744199/10000000000000, 10006675744200/10000000000000,
  20000013504067/10000000000000, 20000013504068/10000000000000,
  299866980/100000000, 299866981/100000000⟩
theorem ring8_certified : checks ring8 := by decide +kernel

def ring10 : Bounds := ⟨10,
  10000907216367/10000000000000, 10000907216368/10000000000000,
  20000000247338/10000000000000, 20000000247339/10000000000000,
  299981864/100000000, 299981865/100000000⟩
theorem ring10_certified : checks ring10 := by decide +kernel

def ring12 : Bounds := ⟨12,
  10000122866885/10000000000000, 10000122866886/10000000000000,
  20000000004530/10000000000000, 20000000004531/10000000000000,
  299997542/100000000, 299997543/100000000⟩
theorem ring12_certified : checks ring12 := by decide +kernel

theorem ring2_real : conclusion ring2 := certify _ ring2_certified
theorem ring4_real : conclusion ring4 := certify _ ring4_certified
theorem ring6_real : conclusion ring6 := certify _ ring6_certified
theorem ring8_real : conclusion ring8 := certify _ ring8_certified
theorem ring10_real : conclusion ring10 := certify _ ring10_certified
theorem ring12_real : conclusion ring12 := certify _ ring12_certified
lemma ratio_pos (c x : ℝ) (hc : 0 < c) (hx : c < x) :
    0 < (x-c)/(x+c) := div_pos (sub_pos.mpr hx) (by linarith)

lemma ratio_lt (c : ℝ) (hc : 0 < c) {x y : ℝ} (hx : c < x) (hxy : x < y) :
    (x-c)/(x+c) < (y-c)/(y+c) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < x+c) (by linarith : 0 < y+c)).2
  nlinarith [mul_pos hc (sub_pos.mpr hxy)]

lemma dimer_mono : StrictMonoOn (dimer : ℝ → ℝ) (Ioi 1) := by
  intro x hx y _ hxy
  exact ratio_lt 1 (by norm_num) hx hxy

lemma trimer_mono : StrictMonoOn (trimer : ℝ → ℝ) (Ioi 2) := by
  intro x hx y hy hxy
  have hx' : 2 < x := hx
  have hy' : 2 < y := hy
  unfold trimer
  calc
    _ < ((y-2)/(y+2))*((x-1)/(x+1)) :=
      mul_lt_mul_of_pos_right (ratio_lt 2 (by norm_num) hx' hxy)
        (ratio_pos 1 x (by norm_num) (by linarith))
    _ < _ := mul_lt_mul_of_pos_left (ratio_lt 1 (by norm_num) (by linarith) hxy)
      (ratio_pos 2 y (by norm_num) hy')

lemma weighted_mono (c ell : ℝ) (he : 0 < ell) (f : ℝ → ℝ)
    (hm : StrictMonoOn f (Ioi c)) (hp : ∀ x ∈ Ioi c, 0 < f x) :
    StrictMonoOn (fun x : ℝ => f x * Real.exp (ell*x)) (Ioi c) := by
  intro x hx y hy hxy
  calc
    _ < f y * Real.exp (ell*x) := mul_lt_mul_of_pos_right (hm hx hy hxy) (Real.exp_pos _)
    _ < _ := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy he)) (hp y hy)

theorem dimer_root_unique {ell a b : ℝ} (he : 0 < ell) (ha : 1 < a) (hb : 1 < b)
    (ha' : dimer a * Real.exp (ell*a) = 1)
    (hb' : dimer b * Real.exp (ell*b) = 1) : a = b := by
  have h := weighted_mono 1 ell he dimer dimer_mono
    (fun x hx => ratio_pos 1 x (by norm_num) hx)
  exact h.injOn ha hb (ha'.trans hb'.symm)

theorem trimer_root_unique {ell a b : ℝ} (he : 0 < ell) (ha : 2 < a) (hb : 2 < b)
    (ha' : trimer a * Real.exp (ell*a) = 1)
    (hb' : trimer b * Real.exp (ell*b) = 1) : a = b := by
  have h := weighted_mono 2 ell he trimer trimer_mono (fun x hx => by
    have hx' : 2 < x := hx
    exact mul_pos (ratio_pos 2 x (by norm_num) hx')
      (ratio_pos 1 x (by norm_num) (by linarith)))
  exact h.injOn ha hb (ha'.trans hb'.symm)

#print axioms ring2_real
#print axioms ring4_real
#print axioms ring6_real
#print axioms ring8_real
#print axioms ring10_real
#print axioms ring12_real
#print axioms dimer_root_unique
#print axioms trimer_root_unique
end FiniteRingReal
