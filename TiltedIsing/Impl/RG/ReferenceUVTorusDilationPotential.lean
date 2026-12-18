-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # The potential bounds of the dilated potential (O2, route (b), step (2))

If `v` satisfies the three potential bounds on the torus of side `L` (with any
weight parameter `κ`), then the dilated potential `v'(z) = 2^{-2s} v(2^{-s} z)` on the torus of
side `L' = 2^s L` satisfies them for every weight parameter `κ' ≥ 0`, with explicit constants
depending on `L, s, κ, κ'` and the constants of `v`. No smallness is involved: the structure
`ReferenceUVTorusPotentialBounds` carries the sup, weighted variation and weighted Hessian bounds
as parameters.

## Statement
* `referenceUV_torusPotentialBounds_dilate`: helper (no source line; ingredient of O2 at fixed
 `L`). Quantifiers: `L > 0`, `s`, `κ, vInf, v₁, v₂`, `v` with the bounds, `κ' ≥ 0`; conclusion
 `∃ vInf' v₁' v₂' ≥ 0` (depending on `L, s, κ, κ', vInf, v₂`) with the bounds of the dilated
 potential at `(L', κ')`. Premises: only the displayed ones.
* `referenceUV_torus_lintegral_dilateBack`: helper, change of variables `T_{L'} → T_L`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TiltedIsing.Impl.RG

private theorem toSquareTorus_cont (L : ℝ) : Continuous (referenceUV_toSquareTorus L) :=
  ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)

theorem referenceUV_torusDilationBack_toSquareTorus' (L : ℝ) (hL : 0 < L) (s : ℤ)
    (y : ℝ × ℝ) :
    referenceUV_torusDilationBack L hL s (referenceUV_toSquareTorus ((2 : ℝ)^s * L) y) =
      referenceUV_toSquareTorus L (((2 : ℝ)^s)⁻¹ • y) := by
  have h := referenceUV_torusDilationBack_toSquareTorus L hL s (((2 : ℝ)^s)⁻¹ • y)
  rwa [smul_inv_smul₀ (referenceUV_two_zpow_pos s).ne'] at h

/-- Change of variables along the rescaling `T_{2^s L} → T_L`. -/
theorem referenceUV_torus_lintegral_dilateBack (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (s : ℤ)
    [Fact (0 < (2 : ℝ)^s * L)] (G : ReferenceUVSquareTorus L → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G (referenceUV_torusDilationBack L hL s z) =
      ENNReal.ofReal (((2 : ℝ)^s)^2) * ∫⁻ z, G z := by
  have hl := referenceUV_two_zpow_pos s
  have hg : Measurable (fun y : ℝ × ℝ => G (referenceUV_toSquareTorus L (((2 : ℝ)^s)⁻¹ • y))) :=
    hG.comp ((toSquareTorus_cont L).measurable.comp (measurable_const_smul _))
  have h1 : ∫⁻ z, G (referenceUV_torusDilationBack L hL s z) =
      ∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2),
        G (referenceUV_toSquareTorus L (((2 : ℝ)^s)⁻¹ • y)) := by
    refine Eq.trans ?_ ((referenceUV_squareCellLift_preserving ((2 : ℝ)^s * L)).lintegral_comp hg)
    refine lintegral_congr (fun z => ?_)
    simp only [← referenceUV_torusDilationBack_toSquareTorus' L hL s,
      referenceUV_squareCellLift_quotient]
  have h2 : ∫⁻ z, G z = ∫⁻ u in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
      G (referenceUV_toSquareTorus L u) := by
    refine Eq.trans ?_ ((referenceUV_squareCellLift_preserving L).lintegral_comp
      (hG.comp (toSquareTorus_cont L).measurable))
    refine lintegral_congr (fun z => ?_)
    simp only [referenceUV_squareCellLift_quotient]
  have hm := lintegral_map hg (measurable_const_smul ((2 : ℝ)^s))
    (μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))
  rw [referenceUV_closedBall_map_dilate, lintegral_smul_measure, smul_eq_mul] at hm
  simp only [inv_smul_smul₀ hl.ne'] at hm
  rw [h1, h2, ← hm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : ((2 : ℝ)^s)^2 * (((2 : ℝ)^s)⁻¹)^2 = 1 := by field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

private theorem edgeWeight_le (κ r R : ℝ) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    referenceUV_edgeWeight κ r ≤ referenceUV_edgeWeight κ R := by
  unfold referenceUV_edgeWeight
  apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) _ (Real.exp_pos _).le
    (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrR) (by positivity))

private theorem edgeWeight_ge (κ r R : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    Real.exp (-(2 * |κ| * Real.sqrt R)) ≤ referenceUV_edgeWeight κ r := by
  unfold referenceUV_edgeWeight
  have h1 : (1 : ℝ) ≤ (1 + r)^2 := by nlinarith
  have h2 : Real.exp (-(2 * |κ| * Real.sqrt R)) ≤ Real.exp (2 * κ * Real.sqrt r) := by
    apply Real.exp_le_exp.mpr
    have hs : Real.sqrt r ≤ Real.sqrt R := Real.sqrt_le_sqrt hrR
    have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hk : -|κ| ≤ κ := neg_abs_le κ
    nlinarith [abs_nonneg κ]
  calc Real.exp (-(2 * |κ| * Real.sqrt R)) ≤ 1 * Real.exp (2 * κ * Real.sqrt r) := by linarith
    _ ≤ (1 + r)^2 * Real.exp (2 * κ * Real.sqrt r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private theorem torus_norm_le (L : ℝ) (hL : 0 < L) (z : ReferenceUVSquareTorus L) :
    ‖z‖ ≤ L / 2 := by
  have h1 := AddCircle.norm_le_half_period L (x := z.1) hL.ne'
  have h2 := AddCircle.norm_le_half_period L (x := z.2) hL.ne'
  rw [abs_of_pos hL] at h1 h2
  exact norm_prod_le_iff.mpr ⟨h1, h2⟩

/-- **The dilated potential satisfies the potential bounds**, with constants depending on
`L`, `s`, `κ`, `κ'` and the constants of `v`. -/
theorem referenceUV_torusPotentialBounds_dilate (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (s : ℤ)
    [Fact (0 < (2 : ℝ)^s * L)] (κ vInf v₁ v₂ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v) (κ' : ℝ) (hκ' : 0 ≤ κ') :
    ∃ vInf' v₁' v₂' : ℝ, 0 ≤ vInf' ∧ 0 ≤ v₁' ∧ 0 ≤ v₂' ∧
      ReferenceUVTorusPotentialBounds ((2 : ℝ)^s * L) κ' vInf' v₁' v₂'
        (referenceUV_dilatedPotential L hL s v) := by
  set lam := (2 : ℝ)^s with hlam
  have hl : 0 < lam := referenceUV_two_zpow_pos s
  set L' := lam * L
  have hL' : 0 < L' := mul_pos hl hL
  set v' := referenceUV_dilatedPotential L hL s v
  set back := referenceUV_torusDilationBack L hL s
  have hback : Continuous back := referenceUV_torusDilationBack_continuous L hL s
  have hInf : 0 ≤ vInf := (norm_nonneg _).trans (hv.supNorm 0)
  set c : ℝ := (lam^2)⁻¹
  have hc : 0 < c := by positivity
  set vInf' := c * vInf
  set W := referenceUV_edgeWeight κ' (L' / 2)
  have hW : 0 ≤ W := by unfold W referenceUV_edgeWeight; positivity
  have hv'c : Continuous v' := continuous_const.mul (hv.continuous.comp hback)
  have hsup : ∀ z, ‖v' z‖ ≤ vInf' := by
    intro z
    simp only [v', referenceUV_dilatedPotential, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hv.supNorm _) (by positivity)
  have hw' : ∀ z : ReferenceUVSquareTorus L',
      referenceUV_torusScalarEdgeWeight L' κ' z ≤ ENNReal.ofReal W := fun z =>
    ENNReal.ofReal_le_ofReal (edgeWeight_le κ' _ _ hκ' (norm_nonneg _) (torus_norm_le L' hL' z))
  have hwm : Measurable (referenceUV_torusScalarEdgeWeight L' κ') :=
    referenceUV_torusScalarEdgeWeight_measurable L' κ'
  set V : ℝ := (volume (univ : Set (ReferenceUVSquareTorus L'))).toReal
  have hV : volume (univ : Set (ReferenceUVSquareTorus L')) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- the Hessian data of `v`
  obtain ⟨hC2, D, hDm, hD, hDint⟩ := hv.hessian
  set m : ℝ := Real.exp (-(2 * |κ| * Real.sqrt (L / 2)))
  have hm : 0 < m := Real.exp_pos _
  set v₂' : ℝ := W * (c * (lam⁻¹)^2) * lam^2 * m⁻¹ * max v₂ 0
  refine ⟨vInf', vInf' * W * V, v₂', by positivity, by positivity, by positivity, ?_⟩
  refine ⟨hv'c, ?_, hsup, ?_, ?_⟩
  · intro z
    have hneg : referenceUV_torusDilationBack L hL s (-z) =
        -referenceUV_torusDilationBack L hL s z := by
      simp only [referenceUV_torusDilationBack]
      refine Prod.ext ?_ ?_ <;> simp [map_neg]
    simp only [v', referenceUV_dilatedPotential]
    rw [hneg, hv.even]
  · have hv₀ : Integrable v' volume :=
      hv'c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v')
    rw [Measure.variation_withDensityᵥ hv₀, lintegral_withDensity_eq_lintegral_mul₀
      hv'c.measurable.enorm.aemeasurable hwm.aemeasurable]
    calc (∫⁻ z, (fun z => ‖v' z‖ₑ) z * referenceUV_torusScalarEdgeWeight L' κ' z)
        ≤ ∫⁻ _z : ReferenceUVSquareTorus L', ENNReal.ofReal vInf' * ENNReal.ofReal W := by
          refine lintegral_mono (fun z => mul_le_mul' ?_ (hw' z))
          show ‖v' z‖ₑ ≤ _
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hsup z)
      _ = ENNReal.ofReal (vInf' * W * V) := by
          rw [lintegral_const, hV, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  · -- the Hessian bound
    set A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := lam⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    set g := v ∘ referenceUV_toSquareTorus L
    have hfun : v' ∘ referenceUV_toSquareTorus L' = (c : ℂ) • (g ∘ A) := by
      funext y
      simp only [Function.comp_apply, v', referenceUV_dilatedPotential, Pi.smul_apply,
        smul_eq_mul, A, g, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      rw [referenceUV_torusDilationBack_toSquareTorus' L hL s y]
    have hgA : ContDiff ℝ 2 (g ∘ A) := hC2.comp A.contDiff
    have hA : ‖A‖ ≤ lam⁻¹ := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
      exact mul_le_of_le_one_right (inv_pos.mpr hl).le (ContinuousLinearMap.norm_id_le)
    refine ⟨by rw [hfun]; exact hgA.const_smul (c : ℂ), fun w => ENNReal.ofReal (c * (lam⁻¹)^2) *
      D (back w), (hDm.comp hback.measurable).const_mul _, fun y => ?_, ?_⟩
    · rw [hfun, iteratedFDeriv_const_smul_apply hgA.contDiffAt,
        A.iteratedFDeriv_comp_right hC2 y (le_refl _)]
      have hy : referenceUV_toSquareTorus L (A y) = back (referenceUV_toSquareTorus L' y) :=
        (referenceUV_torusDilationBack_toSquareTorus' L hL s y).symm
      calc ‖(c : ℂ) • (iteratedFDeriv ℝ 2 g (A y)).compContinuousLinearMap fun _ => A‖ₑ
          ≤ ENNReal.ofReal (c * (lam⁻¹)^2) * ‖iteratedFDeriv ℝ 2 g (A y)‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_left₀ (norm_nonneg _) hA 2
        _ ≤ ENNReal.ofReal (c * (lam⁻¹)^2) * D (back (referenceUV_toSquareTorus L' y)) := by
            rw [← hy]
            exact mul_le_mul' le_rfl (hD (A y))
    · -- the weighted integral
      have hlow : ∀ z : ReferenceUVSquareTorus L, D z ≤
          ENNReal.ofReal m⁻¹ * (referenceUV_torusScalarEdgeWeight L κ z * D z) := by
        intro z
        have hz : ENNReal.ofReal m ≤ referenceUV_torusScalarEdgeWeight L κ z :=
          ENNReal.ofReal_le_ofReal (edgeWeight_ge κ _ _ (norm_nonneg _) (torus_norm_le L hL z))
        calc D z = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * D z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hm).le,
                inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hz le_rfl)
      have hDint' : ∫⁻ z, D z ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (max v₂ 0) := by
        calc ∫⁻ z, D z ≤ ∫⁻ z, ENNReal.ofReal m⁻¹ *
              (referenceUV_torusScalarEdgeWeight L κ z * D z) := lintegral_mono hlow
          _ = ENNReal.ofReal m⁻¹ * ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * D z :=
              lintegral_const_mul _ ((referenceUV_torusScalarEdgeWeight_measurable L κ).mul hDm)
          _ ≤ _ := mul_le_mul' le_rfl (hDint.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      calc (∫⁻ z, referenceUV_torusScalarEdgeWeight L' κ' z *
            (ENNReal.ofReal (c * (lam⁻¹)^2) * D (back z)))
          ≤ ∫⁻ z, ENNReal.ofReal W * (ENNReal.ofReal (c * (lam⁻¹)^2) * D (back z)) :=
            lintegral_mono (fun z => mul_le_mul' (hw' z) le_rfl)
        _ = ENNReal.ofReal W * (ENNReal.ofReal (c * (lam⁻¹)^2) *
            (ENNReal.ofReal (lam^2) * ∫⁻ z, D z)) := by
            rw [lintegral_const_mul (ENNReal.ofReal W)
                (f := fun z => ENNReal.ofReal (c * (lam⁻¹)^2) * D (back z))
                ((hDm.comp hback.measurable).const_mul _),
              lintegral_const_mul (ENNReal.ofReal (c * (lam⁻¹)^2)) (f := fun z => D (back z))
                (hDm.comp hback.measurable),
              referenceUV_torus_lintegral_dilateBack L hL s D hDm]
        _ ≤ ENNReal.ofReal W * (ENNReal.ofReal (c * (lam⁻¹)^2) * (ENNReal.ofReal (lam^2) *
            (ENNReal.ofReal m⁻¹ * ENNReal.ofReal (max v₂ 0)))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hDint'))
        _ = ENNReal.ofReal v₂' := by
            simp only [v₂']
            rw [← ENNReal.ofReal_mul (inv_pos.mpr hm).le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hW]
            congr 1
            ring

end TiltedIsing.Impl.RG
