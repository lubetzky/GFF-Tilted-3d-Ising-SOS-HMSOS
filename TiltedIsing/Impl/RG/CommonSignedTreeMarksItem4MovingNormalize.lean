-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilChartMaps
public import TiltedIsing.Impl.RG.JetKernelDegreeMultiplier

import TiltedIsing.Impl.RG.JetKernelNormalizationTrim
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Moving field normalization with a strict degree reserve

The field division at each positive shell of Theorem 5.17 [`thm:conditional-renormalized-trees`],
acts on all anchored degrees, including the carry of a previous address.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private noncomputable def fullDegreeProjection (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) (d : ℕ) :
    JetKernelTreeFullSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q := by
  let b (n : ℕ) : ℂ := if n = d then 1 else 0
  have hmass (K : JetKernel p) : (K.degreeMultiply b).normAt Q.κ Q.ρ Q.s ≤
      K.normAt Q.κ Q.ρ Q.s := by
    simpa only [ENNReal.ofReal_one, one_mul] using
      K.degreeMultiply_normAt_le b 1 zero_le_one (by intro n; simp [b]; split <;> norm_num)
        Q.κ Q.ρ Q.s Q.scale_pos.le
  let L : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetKernelTreeFullSpace p Q :=
    { toFun := fun K => ⟨K.val.degreeMultiply b, (hmass K.val).trans_lt K.property⟩
      map_add' := by
        intro K W
        apply Subtype.ext
        apply JetKernel.ext_value
        funext n a x
        exact mul_add _ _ _
      map_smul' := by
        intro c K
        apply Subtype.ext
        apply JetKernel.ext_value
        funext n a x
        exact mul_left_comm _ _ _ }
  exact L.mkContinuous 1 (fun K => by
    change ((K.val.degreeMultiply b).normAt Q.κ Q.ρ Q.s).toReal ≤
      1 * (K.val.normAt Q.κ Q.ρ Q.s).toReal
    rw [one_mul]
    exact ENNReal.toReal_mono K.property.ne (hmass K.val))

private theorem fullDegreeProjection_norm_le (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) (d : ℕ) :
    ‖fullDegreeProjection p Q d‖ ≤ 1 := by
  unfold fullDegreeProjection
  apply LinearMap.mkContinuous_norm_le
  norm_num

private noncomputable def fullDegreeSeries (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) :
    FormalMultilinearSeries ℂ ℂ
      (JetKernelTreeFullSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q) :=
  fun d => (ContinuousMultilinearMap.mkPiAlgebraFin ℂ d ℂ).smulRight
    (fullDegreeProjection p Q d)

private theorem fullDegreeSeries_analyticAt (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fullDegreeSeries p Q).sum z := by
  have hr : 1 ≤ (fullDegreeSeries p Q).radius := by
    apply (fullDegreeSeries p Q).le_radius_of_bound (r := 1) 1
    intro d
    simpa only [fullDegreeSeries, ContinuousMultilinearMap.norm_smulRight,
      ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, NNReal.coe_one, one_pow, mul_one]
      using fullDegreeProjection_norm_le p Q d
  have hf := ((fullDegreeSeries p Q).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num : (0 : ENNReal) < 1) hr)).mono (by norm_num) hr
  apply hf.analyticAt_of_mem
  simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm,
    ENNReal.coe_lt_one_iff] using (show ‖z‖₊ < 1 from hz)

private theorem fullDegreeSeries_val {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (z : ℂ) (hz : ‖z‖ < 1)
    (K : JetKernelTreeFullSpace p Q) :
    ((fullDegreeSeries p Q).sum z K).val = K.val.degreeMultiply (fun d => z ^ d) := by
  let L (d : ℕ) := z ^ d • fullDegreeProjection p Q d
  have hs : Summable (fun d => ‖L d‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro d
    rw [show L d = z ^ d • fullDegreeProjection p Q d from rfl, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (fullDegreeProjection_norm_le p Q d)
      (pow_nonneg (norm_nonneg z) _)).trans_eq (mul_one _)
  have he : (fullDegreeSeries p Q).sum z = ∑' d, L d := by
    apply tsum_congr
    intro d
    simp [fullDegreeSeries, L]
  have hK : Summable (fun d => ‖L d K‖) :=
    (hs.mul_right ‖K‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => (L d).le_opNorm K)
  rw [he, show (∑' d, L d) K = ∑' d, L d K from
    (ContinuousLinearMap.apply ℂ (JetKernelTreeFullSpace p Q) K).map_tsum hs.of_norm]
  rw [jetKernelTreeFullSpace_tsum_val Q _ hK]
  apply JetKernel.ext_value
  funext n a x
  change (∑' d, z ^ d * ((if n / 2 = d then 1 else 0) * K.val.value n a x)) = _
  rw [tsum_eq_single (n / 2)]
  · simp [JetKernel.degreeMultiply]
  · intro d hd
    simp [Ne.symm hd]

private theorem differentiableOn_fullDegreeSeries_apply
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) (U : Set E) (t : E → ℂ)
    (ht : DifferentiableOn ℂ t U) (htn : ∀ x ∈ U, ‖t x‖ < 1)
    (K : E → JetKernelTreeFullSpace p Q) (hK : DifferentiableOn ℂ K U) :
    DifferentiableOn ℂ (fun x => (fullDegreeSeries p Q).sum (t x) (K x)) U := by
  have hG : DifferentiableOn ℂ (fun x => (fullDegreeSeries p Q).sum (t x)) U := by
    intro x hx
    exact (fullDegreeSeries_analyticAt p Q (t x) (htn x hx)).differentiableAt
      |>.comp_differentiableWithinAt x (ht x hx)
  exact hG.clm_apply hK

/-- The input and the complete chart use the same norm at fixed weights. -/
@[expose] noncomputable def item4FullChartOfInput {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) :
    JetKernelFiniteInputSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q := by
  let L : JetKernelFiniteInputSpace p Q →ₗ[ℂ] JetKernelTreeFullSpace p Q :=
    { toFun K := ⟨K.val, K.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine L.mkContinuous 1 (fun K => ?_)
  change (K.val.normAt Q.κ Q.ρ Q.s).toReal ≤ 1 * (K.val.normAt Q.κ Q.ρ Q.s).toReal
  rw [one_mul]

/-- Regard a finite kernel as a prepared input at identical weights. -/
@[expose] noncomputable def item4InputChartOfFull {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) :
    JetKernelTreeFullSpace p Q →L[ℂ] JetKernelFiniteInputSpace p Q := by
  let L : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetKernelFiniteInputSpace p Q :=
    { toFun K := ⟨K.val, K.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine L.mkContinuous 1 (fun K => ?_)
  change (K.val.normAt Q.κ Q.ρ Q.s).toReal ≤ 1 * (K.val.normAt Q.κ Q.ρ Q.s).toReal
  rw [one_mul]

private theorem item4_reference_ratio_norm_lt {ζ : ℂ} {R : ℝ} (hR : 0 < R)
    (hζ : ‖ζ⁻¹‖ < R) : ‖(R : ℂ)⁻¹ / ζ‖ < 1 := by
  rw [div_eq_mul_inv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, inv_mul_eq_div, div_lt_iff₀ hR, one_mul]
  exact hζ

/-- A moving incoming divisor is differentiable jointly with the inherited
kernel on a chart with fixed degree slack. Each value is the literal field
normalization, including its untruncated carry. -/
theorem exists_differentiableOn_item4Normalize_of_degree_reserve
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) (R : ℝ) (hR : 1 ≤ R)
    (U : Set E) (ζ : E → ℂ)
    (hζ : DifferentiableOn ℂ ζ U)
    (hsmall : ∀ x ∈ U, ζ x ≠ 0 ∧ ‖(ζ x)⁻¹‖ < R)
    (F : E → JetKernelTreeFullSpace p
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos (zero_lt_one.trans_le hR) })
    (hF : DifferentiableOn ℂ F U) :
    ∃ B : E → JetKernelFiniteInputSpace p Q, DifferentiableOn ℂ B U ∧
      ∀ x ∈ U, (B x).val = (F x).val.normalize (ζ x) := by
  let A : ℂ := (R : ℂ)⁻¹
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hA : A ≠ 0 := inv_ne_zero (by exact_mod_cast hR₀.ne')
  have hnormA : ‖A⁻¹‖ = R := by simp [A, abs_of_pos hR₀]
  obtain ⟨N, hN⟩ := exists_continuousPencilNormalize (p := p) Q A R hR hnormA.le
  let t (x : E) := A / ζ x
  have hi : DifferentiableOn ℂ (fun x => (ζ x)⁻¹) U :=
    hζ.inv (fun x hx => (hsmall x hx).1)
  have ht : DifferentiableOn ℂ t U := by
    simpa only [t, div_eq_mul_inv] using hi.const_mul A
  have htn (x : E) (hx : x ∈ U) : ‖t x‖ < 1 :=
    item4_reference_ratio_norm_lt hR₀ (hsmall x hx).2
  let K (x : E) : JetKernelTreeFullSpace p Q := item4FullChartOfInput Q (N (F x))
  have hK : DifferentiableOn ℂ K U :=
    ((item4FullChartOfInput Q).comp N).differentiable.comp_differentiableOn hF
  let G (x : E) := (fullDegreeSeries p Q).sum (t x) (K x)
  have hG : DifferentiableOn ℂ G U := differentiableOn_fullDegreeSeries_apply Q U t ht htn K hK
  refine ⟨item4InputChartOfFull Q ∘ G, (item4InputChartOfFull Q).differentiable.comp_differentiableOn hG, ?_⟩
  intro x hx
  change (G x).val = _
  unfold G
  rw [fullDegreeSeries_val Q _ (htn x hx)]
  change (N (F x)).val.degreeMultiply _ = _
  rw [hN]
  exact (F x).val.normalize_reference_degreeMultiply A (ζ x) hA

end TiltedIsing.Impl.RG.Packet3
