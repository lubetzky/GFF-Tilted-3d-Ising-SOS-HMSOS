-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridPieces
import TiltedIsing.Impl.RG.ReferenceLatticeChiralSourceField
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Uniform support radii and local squared masses in the shape chart -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- The lower chart corner of each physical box provides a center with
a uniformly bounded radius on compact shape families. -/
theorem referenceLatticeChiralGridBox_exists_center
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ S ∈ K, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ (n : ℕ) (i : Fin n × Fin n), ∃ z : ℝ × ℝ,
        ∀ x ∈ referenceLatticeChiralGridBox S δ i, momentumNorm (z - x) ≤ d := by
  obtain ⟨E, hE, hb⟩ := referenceLattice_compact_uniform_upper_bound K hK
  refine ⟨2 * E, by positivity, ?_⟩
  intro S hS δ hδ hδ₁ n i
  let v : ℝ × ℝ := (δ * i.1.val, δ * i.2.val)
  let P := referenceLatticeMatrixContinuousLinearEquiv S (hdet S hS)
  refine ⟨P v, ?_⟩
  intro x hx
  let u := referenceLatticeMatrixApply S⁻¹ x
  have hu : u ∈ Ico v.1 (v.1 + δ) ×ˢ Ico v.2 (v.2 + δ) := by
    change u ∈ Ico (δ * i.1.val) (δ * ((i.1.val : ℝ) + 1)) ×ˢ
      Ico (δ * i.2.val) (δ * ((i.2.val : ℝ) + 1)) at hx
    simpa [v, mul_add] using hx
  have hPu : P u = x := by
    change referenceLatticeMatrixApply S (referenceLatticeMatrixApply S⁻¹ x) = x
    rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv S
      (isUnit_iff_ne_zero.mpr (hdet S hS)), referenceLatticeMatrixApply_one]
  have huv : momentumNorm (v - u) ≤ 2 := by
    have hp₁ : |v.1 - u.1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
    have hp₂ : |v.2 - u.2| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hp₁ 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hp₂ 2
    rw [sq_abs] at h₁ h₂
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr
    change (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≤ 2 ^ 2
    nlinarith
  rw [← hPu, ← map_sub]
  exact (hb S hS (v - u)).trans (by nlinarith [mul_le_mul_of_nonneg_left huv hE.le])

/-- A field supported in a box has a squared local spatial norm bounded by
its squared amplitude times the volume of a common-radius ball. -/
theorem referenceLatticeChiralGridPiece_integral_sq_le_amplitude
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) {n : ℕ} (i : Fin n × Fin n)
    (F : (ℝ × ℝ) → ℂ) (hF : Continuous F)
    (z : ℝ × ℝ) (d a : ℝ) (ha : 0 ≤ a)
    (hz : ∀ x ∈ referenceLatticeChiralGridBox S δ i, momentumNorm (z - x) ≤ d)
    (hA : ∀ x ∈ referenceLatticeChiralGridBox S δ i, ‖F x‖ ≤ a) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    let P := referenceLatticeChiralGridPiece S δ i F
    Measurable P ∧ Integrable P μ ∧ Integrable (fun x => ‖P x‖ ^ 2) μ ∧
      (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ (volume : Measure (ℝ × ℝ)).real (Metric.closedBall 0 d) * a ^ 2 := by
  intro μ P
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let Q := referenceLatticeChiralGridBox S δ i
  let T := Metric.closedBall z d
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
  have hQ : MeasurableSet Q := referenceLatticeChiralGridBox_measurableSet S δ i
  have hm : Measurable P := hF.measurable.indicator hQ
  have hp (x : ℝ × ℝ) : ‖P x‖ ≤ a := by
    by_cases hx : x ∈ Q
    · change ‖Q.indicator F x‖ ≤ a
      rw [indicator_of_mem hx]
      exact hA x hx
    · change ‖Q.indicator F x‖ ≤ a
      rwa [indicator_of_notMem hx, norm_zero]
  have hi : Integrable P μ :=
    (integrable_const a).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hp)
  have h₂ : Integrable (fun x => ‖P x‖ ^ 2) μ := by
    apply (integrable_const (a ^ 2)).mono' (hm.norm.pow_const _).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp x) _
  have hc : Q ⊆ T := by
    intro x hx
    change dist x z ≤ d
    rw [dist_comm, dist_eq_norm]
    exact (momentumProductNorm_le _).trans (hz x hx)
  have hpoint (x : ℝ × ℝ) : ‖P x‖ ^ 2 ≤ T.indicator (fun _ => a ^ 2) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp x) _
    · have hn : x ∉ Q := fun h => hx (hc h)
      change ‖Q.indicator F x‖ ^ 2 ≤ T.indicator _ x
      rw [indicator_of_notMem hn, indicator_of_notMem hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hvol : μ.real T ≤ (volume : Measure (ℝ × ℝ)).real (Metric.closedBall 0 d) := by
    change ((volume : Measure (ℝ × ℝ)).restrict D T).toReal ≤ _
    rw [Measure.restrict_apply hT]
    change ((volume : Measure (ℝ × ℝ)) (T ∩ D)).toReal ≤
      ((volume : Measure (ℝ × ℝ)) (Metric.closedBall 0 d)).toReal
    rw [← Measure.addHaar_closedBall_center volume z d]
    exact ENNReal.toReal_mono (isCompact_closedBall z d).measure_lt_top.ne
      (measure_mono inter_subset_left)
  refine ⟨hm, hi, h₂, (integral_mono h₂ ((integrable_const _).indicator hT) hpoint).trans ?_⟩
  rw [integral_indicator hT, setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hvol (sq_nonneg _)

end TiltedIsing.Impl.RG
