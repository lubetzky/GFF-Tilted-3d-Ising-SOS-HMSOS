-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import Mathlib.Tactic

/-! # Scale powers in the rooted vacuum estimate -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal NNReal

/-- After undoing the common row factor, each pinned merger replaces
a summed covariance by a pointwise one. Its two additional scale
powers cancel the inverse area associated to the marked child.
The ordinary children retain the inverse area of the dimensionless
jet norm (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGVacuum_pinnedScaleFactor_eq {r q : ℕ}
    (M : Finset (Fin (r + 1))) (hM : M.Nonempty) (hqr : r ≤ q)
    (f : Fin (r + 1) → ℕ) (hf : ∑ i, f i = q + q)
    {s Cgram : ℝ} (hs : 0 < s) (hgram : 0 < Cgram) (Cint Cpoint : ℝ)
    (N : Fin (r + 1) → ℝ) :
    ((Cgram * s) ^ (q - r) *
      ((Cpoint * s ^ 3) ^ (M.card - 1) * (Cint * s) ^ (r + 1 - M.card)) *
      ∏ i, (4 : ℝ) ^ (f i) * N i) / (s ^ 2) ^ r =
    (Cpoint / Cgram) ^ (M.card - 1) * (Cint / Cgram) ^ (r + 1 - M.card) *
      ∏ i, ((4 * Real.sqrt (Cgram * s)) ^ (f i) * N i) /
        (if i ∈ M then 1 else s ^ 2) := by
  let a := M.card - 1
  let b := r + 1 - M.card
  have hm : 0 < M.card := M.card_pos.mpr hM
  have hcard : M.card ≤ r + 1 := by simpa using M.card_le_univ
  have hab : a + b = r := by dsimp [a, b]; omega
  have hq : q - r + (a + b) = q := by omega
  let x := Cgram * s
  have hx : 0 < x := mul_pos hgram hs
  have hp : Cpoint * s ^ 3 = x * ((Cpoint / Cgram) * s ^ 2) := by
    dsimp [x]
    field_simp
  have hi : Cint * s = x * (Cint / Cgram) := by
    dsimp [x]
    field_simp
  have hnum :
      (Cgram * s) ^ (q - r) * ((Cpoint * s ^ 3) ^ a * (Cint * s) ^ b) =
      x ^ q * ((Cpoint / Cgram) ^ a * (Cint / Cgram) ^ b * (s ^ 2) ^ a) := by
    rw [hp, hi, mul_pow x, mul_pow x, mul_pow (Cpoint / Cgram)]
    change x ^ (q - r) * (x ^ a * ((Cpoint / Cgram) ^ a * (s ^ 2) ^ a) *
      (x ^ b * (Cint / Cgram) ^ b)) = _
    calc
      _ = (x ^ (q - r) * (x ^ a * x ^ b)) *
          ((Cpoint / Cgram) ^ a * (Cint / Cgram) ^ b * (s ^ 2) ^ a) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hq]
  have hden : (∏ i : Fin (r + 1), if i ∈ M then 1 else s ^ 2) = (s ^ 2) ^ b := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ M)]
    simp [b]
  have hsqrt : (∏ i, (Real.sqrt x) ^ (f i)) = x ^ q := by
    rw [Finset.prod_pow_eq_pow_sum, hf, ← two_mul, pow_mul, Real.sq_sqrt hx.le]
  rw [show M.card - 1 = a from rfl, show r + 1 - M.card = b from rfl, hnum]
  simp only [Finset.prod_div_distrib, mul_pow, Finset.prod_mul_distrib, hden]
  rw [show Cgram * s = x from rfl, hsqrt, show (s ^ 2) ^ r = (s ^ 2) ^ a * (s ^ 2) ^ b by
    rw [← pow_add, hab]]
  have hsa : (s ^ 2) ^ a ≠ 0 := by positivity
  have hsb : (s ^ 2) ^ b ≠ 0 := by positivity
  field_simp

/-- The dimensionless norm of an ordinary child is its
summed vacuum degree mass at the incoming reserve. -/
theorem JetKernel.FiniteAt.vacuumDegreeMass_sum_eq
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s : ℝ}
    (hU : U.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) :
    let a (n : ℕ) := (ρ * Real.sqrt s) ^ (n + 2) *
      (U.degreeNorm κ s n).toReal / s ^ 2
    Summable a ∧ ∑' n, a n = (U.normAt κ ρ s).toReal := by
  intro a
  let b (n : ℕ) := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    U.degreeNorm κ s n
  have hfinite : (∑' n, b n) < ⊤ := hU
  have he (n : ℕ) : (b n).toReal = a n := by
    have hpow : (Real.sqrt s) ^ (n + 2) = s ^ ((n + 2 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      push_cast
      ring
    dsimp only [a, b]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow, hpow,
      Real.rpow_sub hs, Real.rpow_ofNat]
    ring
  constructor
  · simpa only [he] using ENNReal.summable_toReal hfinite.ne
  · calc
      _ = ∑' n, (b n).toReal := tsum_congr fun n => (he n).symm
      _ = _ := (ENNReal.tsum_toReal_eq (fun n =>
        (lt_of_le_of_lt (ENNReal.le_tsum n) hfinite).ne)).symm

/-- The only geometric degree cost from a marked first-step child
is its own spatial norm reserve, together with the Gram, history and
color factors. The logarithmic Taylor radius stays per source mark. -/
theorem sourceRGInitialMarkedChildBudget_vacuumDegree_eq
    (c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) {s Cgram : ℝ} (f m : ℕ) :
    (4 * Real.sqrt (Cgram * s)) ^ f *
      ((2 : ℝ) ^ f * (sourceRGInitialMarkedChildBudget c ρm B f m / (f.factorial : ℝ))) =
    (4 * B.toReal * (ρm : ℝ)⁻¹ ^ m) *
      (16 * Real.sqrt (Cgram * s) / min 1 c.val) ^ f := by
  have hc : 0 < min (1 : ℝ) c.val := lt_min one_pos c.property
  have hr : 0 < (ρm : ℝ) := by exact_mod_cast hρm
  have hf : (f.factorial : ℝ) ≠ 0 := by positivity
  unfold sourceRGInitialMarkedChildBudget
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, mul_pow, div_pow, inv_pow]
  field_simp
  have h16 : (16 : ℝ) ^ f = 4 ^ f * 2 ^ f * 2 ^ f := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [h16]
  ring

end TiltedIsing.Impl.RG

end
