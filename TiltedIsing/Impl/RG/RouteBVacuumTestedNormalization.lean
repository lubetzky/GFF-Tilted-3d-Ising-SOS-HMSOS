-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumPinEngineering
public import TiltedIsing.Impl.RG.RouteBVacuumInheritedTestedCaps

import Mathlib.Tactic

/-! # Scalar colour normalization at the observation restart -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- After dividing by the respective sourced and ordinary field prices,
the scalar parent leaves the original factorials, the canonical colour
parameter and the scale loss from holding the sourced pivots fixed. -/
theorem packet9_vacuumTested_colorFactor
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    {b s c₁ cΓ θ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) (hqr : r ≤ vacuumPairs d) :
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let n i := (d.family.words i).length
    let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
      else sineBranchDegreeWeight b s (n i)
    ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r)) *
      (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
          (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
        ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)) *
      (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹) =
    ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
      (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
        ∏ i, (Real.sqrt (cΓ / ‖ζ‖) / b) ^ n i) *
      ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) := by
  intro p n g
  let T (i : {i : Fin (r + 1) // i ≠ owner 0}) := i.val ∈ Set.range owner
  let L := c₁ / s
  let K := (cΓ * s) ^ (1 - θ) * L ^ θ
  let w i := sineBranchDegreeWeight b s (n i)
  let f (i : Fin (r + 1)) : ℝ := if i ∈ Set.range owner then s ^ 2 else 1
  let C := ((m + 1).factorial : ℝ)⁻¹ * ((r + 1).factorial : ℝ)⁻¹ *
    ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)
  let N := ‖jetKernelOneStepDatumNormalization d.family‖
  let J := (cΓ * s) ^ (vacuumPairs d - r) * ∏ i, if T i then K else L
  let U i := ‖ζ⁻¹ ^ (n i / 2)‖
  let v := ‖ζ‖
  have hv : 0 < v := norm_pos_iff.mpr hζ
  have hL : 0 ≤ L := div_nonneg h₁.le hs.le
  have hK : 0 ≤ K := by unfold K; positivity
  have hw i : 0 < w i := by unfold w sineBranchDegreeWeight; positivity
  have hf i : 0 < f i := by unfold f; split <;> positivity
  have hgf i : g i = f i * w i := by
    by_cases hi : i ∈ Set.range owner
    · simp only [g, f, ite_eq_left hi, w, sineBranchDegreeWeight]
      have hscale : s ^ ((n i : ℝ) / 2) = s ^ 2 * s ^ ((n i : ℝ) / 2 - 2) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
        congr 1
        ring
      rw [hscale]
      ring
    · simp only [g, f, ite_eq_right hi, w, one_mul]
  have hg i : 0 < g i := by rw [hgf]; exact mul_pos (hf i) (hw i)
  have hParent : ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ = C * N := by
    simp only [Item5VacuumRootedLabel.parentNormalizer, norm_mul, norm_inv, Complex.norm_natCast, norm_prod, C, N]
    ac_rfl
  have hLine : (∏ _i : {i // T i}, K) * (∏ _i : {i // ¬ T i}, L) =
      ∏ i, if T i then K else L := by
    rw [← Fintype.prod_subtype_mul_prod_subtype T (fun i => if T i then K else L)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => (ite_eq_left i.property).symm
    · exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.property).symm
  have hJ : N * J =
      (c₁ / cΓ) ^ r * ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))) *
      ∏ i, ((Real.sqrt cΓ / b) ^ n i * g i) := by
    have hraw := packet9_vacuumMixed_parentPrice_eq d owner (θ := θ) hb hs h₁ hΓ hqr
    change N * J = _ at hraw
    rw [hraw, ← packet9_vacuumSourceSquare_prod owner s, ← Finset.prod_mul_distrib]
    congr 1
    · ac_rfl
    · apply Finset.prod_congr rfl
      intro i _
      have hn : n i = d.degree i + 2 := d.length i
      rw [hgf]
      change f i * ((Real.sqrt cΓ / b) ^ (d.degree i + 2) *
        sineBranchDegreeWeight b s (d.degree i + 2)) = (Real.sqrt cΓ / b) ^ n i * (f i * w i)
      rw [← hn]
      unfold w
      ac_rfl
  have hparameter i : (Real.sqrt cΓ / b) ^ n i * U i =
      (Real.sqrt (cΓ / v) / b) ^ n i := by
    obtain ⟨a, ha⟩ := d.even i
    have hn : n i = a + a := (d.length i).trans ha
    have hh : n i / 2 = a := by omega
    rw [show U i = v⁻¹ ^ (n i / 2) by simp [U, v], hh, hn, ← two_mul a, pow_mul, pow_mul, ← mul_pow]
    congr 1
    rw [div_pow, div_pow, Real.sq_sqrt hΓ.le, Real.sq_sqrt (div_nonneg hΓ.le hv.le)]
    ring
  have hproduct :
      (∏ i, (Real.sqrt cΓ / b) ^ n i * g i) * ∏ i, U i * (g i)⁻¹ =
      ∏ i, (Real.sqrt (cΓ / v) / b) ^ n i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [show ((Real.sqrt cΓ / b) ^ n i * g i) * (U i * (g i)⁻¹) =
        ((Real.sqrt cΓ / b) ^ n i * U i) * (g i * (g i)⁻¹) by ac_rfl,
      mul_inv_cancel₀ (hg i).ne', mul_one, hparameter]
  simp_rw [← ofReal_norm, hParent, ← ENNReal.ofReal_inv_of_pos (hg _),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hg i).le))]
  change ENNReal.ofReal (C * N) * ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r)) *
    (ENNReal.ofReal (∏ _i : {i // T i}, K) * ENNReal.ofReal (∏ _i : {i // ¬ T i}, L)) *
    ENNReal.ofReal (∏ i, U i * (g i)⁻¹) = _
  have hLineE :
      ENNReal.ofReal (∏ _i : {i // T i}, K) * ENNReal.ofReal (∏ _i : {i // ¬ T i}, L) =
        ENNReal.ofReal (∏ i, if T i then K else L) := by
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => hK)), hLine]
  rw [hLineE]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = C * (N * J) * (∏ i, U i * (g i)⁻¹) := by unfold J; ac_rfl
    _ = C * ((c₁ / cΓ) ^ r * ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
        ((∏ i, (Real.sqrt cΓ / b) ^ n i * g i) * (∏ i, U i * (g i)⁻¹)) := by
      rw [hJ]
      ac_rfl
    _ = _ := by
      rw [hproduct]
      unfold C v
      ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
