-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceBranchUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget

import Mathlib.Tactic

/-! # Mixed field units in the positive-source branching count -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A lower bound for each incoming ratio and a common upper bound for the
paired lines and entries suffice in the mixed branch. The lower ratio
controls the retained legs and the quotient of the two bounds enters only
the contracted legs. The source allocation keeps its original factorials. -/
theorem item5_sourceBranch_mixed_paired_engineering_le {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hpair : r - 1 ≤ d.pairs)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (b s c₁ cΓ L U : ℝ) (ζ : Fin r → ℂ)
    (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hL : 0 < L) (hU : 0 ≤ U) (hζ : ∀ i, L ≤ ‖ζ i‖) :
    let N := d.external
    let m (i : Fin r) := (subword e owner i).length
    let A := ((e.length.factorial : ℝ)⁻¹ * ∏ i, (m i).factorial)
    let H := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i))
    b ^ N * (s / 2) ^ (-engineeringDimension N e.length) * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      ((U * cΓ * s) ^ (d.pairs - (r - 1)) * (U * c₁ / s) ^ (r - 1)) * (H : ℝ) *
      (∏ i, ‖(ζ i)⁻¹ ^ ((d.degree i + 2) / 2)‖) * A ≤
      (((2 : ℝ) ^ e.length)⁻¹ * A) *
        sineBranchWeight d (1 / Real.sqrt (2 * L)) (Real.sqrt (U / L) * (Real.sqrt cΓ / b))
          (c₁ / cΓ) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) * s ^ m i := by
  intro N m A H
  let h (i : Fin r) := (d.degree i + 2) / 2
  have hcast : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hnorm (i : Fin r) : ‖(ζ i)⁻¹ ^ h i‖ ≤ ‖(L : ℂ)⁻¹ ^ h i‖ := by
    simp only [norm_pow, norm_inv, hcast]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hL (hζ i)) _
  have hratio : 0 ≤ U / L := div_nonneg hU hL.le
  let lines (c : ℝ) := (c * cΓ * s) ^ (d.pairs - (r - 1)) * (c * c₁ / s) ^ (r - 1)
  have hline : lines U = (U / L) ^ d.pairs * lines L := by
    have hUL : U / L * L = U := div_mul_cancel₀ _ hL.ne'
    have he₁ : U * cΓ * s = (U / L) * (L * cΓ * s) := by rw [← mul_assoc, ← mul_assoc, hUL]
    have he₂ : U * c₁ / s = (U / L) * (L * c₁ / s) := by rw [← mul_div_assoc, ← mul_assoc, hUL]
    unfold lines
    rw [he₁, he₂, mul_pow (U / L), mul_pow (U / L), mul_mul_mul_comm, ← pow_add,
      Nat.sub_add_cancel hpair]
  have hweight := item5_sourceBranch_paired_engineering d hpair e owner b s c₁ cΓ
    (L : ℂ) hb hs hcΓ hL'
  simp only [hcast] at hweight
  let C := b ^ N * (s / 2) ^ (-engineeringDimension N e.length) * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hlines : 0 ≤ lines U := by unfold lines; positivity
  have hprod : (∏ i, ‖(ζ i)⁻¹ ^ h i‖) ≤ ∏ i, ‖(L : ℂ)⁻¹ ^ h i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hnorm i)
  change C * lines U * (H : ℝ) * (∏ i, ‖(ζ i)⁻¹ ^ h i‖) * A ≤ _
  calc
    _ ≤ C * lines U * (H : ℝ) * (∏ i, ‖(L : ℂ)⁻¹ ^ h i‖) * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hC hlines) (Nat.cast_nonneg H))) hA
    _ = (U / L) ^ d.pairs * (C * lines L * (H : ℝ) * (∏ i, ‖(L : ℂ)⁻¹ ^ h i‖) * A) := by
      rw [hline]
      ac_rfl
    _ = _ := by
      have hbase : C * lines L * (H : ℝ) * (∏ i, ‖(L : ℂ)⁻¹ ^ h i‖) * A =
          (((2 : ℝ) ^ e.length)⁻¹ * A) *
            sineBranchWeight d (1 / Real.sqrt (2 * L)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
            ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) * s ^ m i := hweight
      rw [hbase, item5_sineBranchWeight_mul_pairRatio d _ _ _ _ hratio]
      ac_rfl

/-- The degree reserve used for the inherited branch also allows the
common pair inflation at a fresh covariance birth. It is fixed before
the source order, the arity and the compared ratios. -/
theorem item5_mixedBranch_birth_degree_reserve {b cΓ : ℝ} (hb : 0 < b)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    1 / Real.sqrt (2 * (95 / 96 : ℝ)) +
      4 * (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) ≤ 1 := by
  have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (2 * (95 / 96 : ℝ)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt : 0 < Real.sqrt (2 * (95 / 96 : ℝ)) := by positivity
  have hretained : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) ≤ 3 / 4 :=
    (div_le_iff₀ hsqrt).mpr (by linarith only [hroot])
  have hinflate : Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) ≤ 2 := by
    calc
      _ ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by norm_num)
  have hcontracted : 4 * (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) ≤
      2 * (4 * (Real.sqrt cΓ / b)) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hinflate (by positivity)
  linarith only [hretained, hcontracted, hdegree]

open Classical in
/-- Sum the inflated mixed weight over the canonical colors at an
ordered allocation. The incoming activity of child `i` carries its own
source dimension. The common source scaling and Taylor allocation are
kept for the subsequent sum over owner maps. -/
theorem item5_sourceBranch_mixed_count_le_of_labelActivities {r : ℕ} (hr : 2 ≤ r)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (b s c₁ cΓ : ℝ) (hb : 0 < b) (hs : 0 < s) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (A : (i : Fin r) → (f : ℕ) → (Fin f → JetLeg) → ℝ)
    (hA : ∀ i f l, 0 ≤ A i f l) :
    let B (i : Fin r) (f : ℕ) (l : Fin f → JetLeg) := s ^ (subword e owner i).length * A i f l
    let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
    let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
    let lam := c₁ / cΓ
    let alloc := ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
      ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)))
    (∀ i, wickSineLabelActivity b s (B i) < ⊤) →
    (∑' d : JetKernelOneStepColorDatum r, alloc * ENNReal.ofReal
      (sineBranchWeight d a θ lam *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          sineBranchDegreeWeight b s (d.degree i + 2) * B i (d.degree i + 2) l else 0)) ≤
      alloc * (ENNReal.ofReal (4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, wickSineLabelActivity b s (B i)) := by
  intro B a θ lam alloc hfinite
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  exact sineBranch_count_le_of_labelActivities hr a θ lam b s (by unfold a; positivity)
    (by unfold θ; positivity) (div_nonneg h₁ hΓ.le) hb hs
    (item5_mixedBranch_birth_degree_reserve hb hdegree) B
    (fun i f l => mul_nonneg (pow_nonneg hs.le _) (hA i f l)) hfinite

end TiltedIsing.Impl.RG.Packet3
