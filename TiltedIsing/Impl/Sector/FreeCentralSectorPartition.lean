-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorStatements

import TiltedIsing.Impl.Sector.FreeCentralSectorHomology

import TiltedIsing.Impl.RG.OverlappingWitnessBerezinMatching
import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
import TiltedIsing.Impl.Dimers.TorusPressureLogTruncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Absolute free normalization by averaging the twisted determinants -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann
open MeasureTheory
open scoped BigOperators Classical Matrix

noncomputable section

private abbrev ModeSite (T : RGTorusShape) := HexCoord ⧸ torusFirstStepModePeriodLattice T
private abbrev Mode (T : RGTorusShape) := AddChar (ModeSite T) ℂ

private theorem mode_det (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    (rgBerezinModeKernel (T := T) w y).det = ∏ η : Mode T, rgBerezinModeSymbol w y η := by
  let B := rgBerezinModeFourierBasis (T := T)
  let K := rgBerezinModeKernel (T := T) w y
  have hop : K.toLin' = rgBerezinModeKernelOperator w y := rfl
  rw [← LinearMap.det_toLin', hop, ← LinearMap.det_toMatrix B]
  have hdiag : LinearMap.toMatrix B B (rgBerezinModeKernelOperator w y) =
      Matrix.diagonal (fun η => rgBerezinModeSymbol w y η) := by
    ext η θ
    rw [LinearMap.toMatrix_apply, rgBerezinModeKernelOperator_fourierBasis]
    by_cases h : η = θ
    · subst η
      simp [B]
    · simp [B, h]
  rw [hdiag, Matrix.det_diagonal]

private theorem complex_sign_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

private theorem mode_det_norm_eq (T : RGTorusShape) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) :
    ‖(rgBerezinModeKernel (T := T) w y).det‖ =
      ‖(rgBerezinTorusKernel (T := T) w y).det‖ := by
  let A := rgBerezinTorusKernel (T := T) w y
  let b := torusFirstStepBlackModeIndex T
  let v := torusFirstStepWhiteModeIndex T
  have hK : rgBerezinModeKernel (T := T) w y =
      torusFirstStepModeGauge y • A.reindex b.symm v.symm := rfl
  rw [hK, Matrix.det_smul, norm_mul, norm_pow, Matrix.det_reindex, norm_mul,
    complex_sign_norm]
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    rw [torusFirstStepModeGauge]
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  simp only [hg, one_pow, one_mul, A]

private theorem rated_weight (ρ : OpenDensitySimplex) (d : Fin 3) :
    ‖rgBerezinLiquidEdgeWeight (Transfer.densityLiquidWeights ρ) d‖ =
      (Transfer.densityLiquidWeights ρ).a * freeWeights ρ d.rev := by
  have ha := (Transfer.densityLiquidWeights ρ).a_pos
  have hb := (Transfer.densityLiquidWeights ρ).b_pos
  have hc := (Transfer.densityLiquidWeights ρ).c_pos
  have hs : 0 < Transfer.densitySineWeight ρ 0 := Transfer.densitySineWeight_pos ρ 0
  have hscale (i : Fin 3) :
      Transfer.densitySineWeight ρ i / Transfer.densitySineMaximum ρ =
        (Transfer.densityLiquidWeights ρ).a *
          (Transfer.densitySineWeight ρ i / Transfer.densitySineWeight ρ 0) := by
    change _ = (Transfer.densitySineWeight ρ 0 / Transfer.densitySineMaximum ρ) * _
    field_simp
  fin_cases d
  · change ‖((Transfer.densityLiquidWeights ρ).c : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact hscale 2
  · change ‖((Transfer.densityLiquidWeights ρ).b : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact hscale 1
  · change ‖((Transfer.densityLiquidWeights ρ).a : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    change (Transfer.densityLiquidWeights ρ).a = (Transfer.densityLiquidWeights ρ).a * 1
    rw [mul_one]

private theorem matching_det_bound (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (y : Fin 3 → ℂ) (hy : ∀ d, ‖y d‖ = 1) :
    ‖(rgBerezinTorusKernel (T := T) (Transfer.densityLiquidWeights ρ) y).det‖ ≤
      (Transfer.densityLiquidWeights ρ).a ^ Fintype.card (RGTorusBlackVertex T) *
        freeSectorPartition ρ T := by
  rw [← berezin_exp_bilinear, rgBerezin_free_gaussian_matching_expansion]
  refine (norm_sum_le _ _).trans_eq ?_
  rw [freeSectorPartition, Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) ?_
  intro M hM
  rw [norm_mul, rgBerezinMatchingSign, complex_sign_norm, one_mul,
    rgBerezinMatchingEdgeWeight, norm_prod]
  simp only [rgBerezinEdgeCoefficient, norm_mul, hy, mul_one, rated_weight]
  rw [Finset.prod_mul_distrib, Finset.prod_const, freeSectorMatchingWeight]
  rw [← Fintype.card_coe, ← Fintype.card_congr (freeSectorEdgeEquiv M)]

local instance freePartitionPeriodPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Phase := AddCircle (2 * Real.pi)

private abbrev PhaseTorus := Phase × Phase

private def phaseLift (k : ℝ × ℝ) : PhaseTorus := (k.1, k.2)

private abbrev phaseMeasure : Measure PhaseTorus :=
  (volume : Measure Phase).prod volume

private theorem phaseLift_preserves :
    MeasurePreserving phaseLift ((volume.prod volume).restrict momentumSquare) phaseMeasure := by
  have hmk := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [he, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hmk
  unfold momentumSquare
  rw [← Measure.prod_restrict]
  refine ⟨hmk.measurable.prodMap hmk.measurable, ?_⟩
  change Measure.map (Prod.map (fun x : ℝ => (x : Phase))
    (fun x : ℝ => (x : Phase))) _ = _
  rw [← Measure.map_prod_map _ _ hmk.measurable hmk.measurable, hmk.map_eq]

private def phaseDispersion (ρ : OpenDensitySimplex) (z : PhaseTorus) : ℂ :=
  1 + (freeWeights ρ 1 : ℂ) * (z.1.toCircle : ℂ) +
    (freeWeights ρ 2 : ℂ) * (z.2.toCircle : ℂ)

private theorem phase_toCircle_coe (x : ℝ) :
    (AddCircle.toCircle (x : Phase) : ℂ) = Complex.exp ((x : ℂ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * Real.pi ≠ 0),
    one_mul, Circle.coe_exp]

private theorem phaseDispersion_lift (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    phaseDispersion ρ (phaseLift k) = freeDispersion (freeWeights ρ) k := by
  simp [phaseDispersion, phaseLift, freeDispersion, phase_toCircle_coe]

private theorem phaseDispersion_continuous (ρ : OpenDensitySimplex) :
    Continuous (phaseDispersion ρ) := by
  have h : Continuous fun x : Phase => (x.toCircle : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  unfold phaseDispersion
  fun_prop

private theorem phaseLog_integrable (ρ : OpenDensitySimplex) :
    Integrable (fun z => Real.log ‖phaseDispersion ρ z‖) phaseMeasure := by
  let g : PhaseTorus → ℝ := fun z => Real.log ‖phaseDispersion ρ z‖
  have hg : Measurable g := ((phaseDispersion_continuous ρ).norm.measurable).log
  apply (phaseLift_preserves.integrable_comp hg.aestronglyMeasurable).mp
  change Integrable (fun k => Real.log ‖phaseDispersion ρ (phaseLift k)‖) _
  simp_rw [phaseDispersion_lift]
  have : IsFiniteMeasure ((volume.prod volume).restrict momentumSquare) := by
    unfold momentumSquare
    rw [← Measure.prod_restrict]
    infer_instance
  let w := Transfer.densityLiquidWeights ρ
  have hm : (fun k => Real.log ‖freeDispersion (freeWeights ρ) k‖) =ᵐ[
      (volume.prod volume).restrict momentumSquare]
        fun k => Real.log ‖kasteleynSymbol w k‖ - Real.log w.a := by
    filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    rw [Transfer.densityLiquid_symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos w.a_pos, Real.log_mul w.a_pos.ne', add_sub_cancel_left]
    apply norm_ne_zero_iff.mpr
    intro hz
    exact hk (by rw [Transfer.densityLiquid_symbol, hz, mul_zero])
  exact ((kasteleynLogNorm_integrableOn_momentumSquare w).sub (integrable_const _)).congr hm.symm

private theorem phaseDispersion_ae_ne_zero (ρ : OpenDensitySimplex) :
    ∀ᵐ z ∂phaseMeasure, phaseDispersion ρ z ≠ 0 := by
  rw [← phaseLift_preserves.map_eq]
  have hset : MeasurableSet {z : PhaseTorus | phaseDispersion ρ z ≠ 0} :=
    ((phaseDispersion_continuous ρ).measurable (measurableSet_singleton 0)).compl
  apply (ae_map_iff phaseLift_preserves.measurable.aemeasurable hset).mpr
  filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square
    (Transfer.densityLiquidWeights ρ)] with k hk
  rw [phaseDispersion_lift]
  intro hz
  exact hk (by rw [Transfer.densityLiquid_symbol, hz, mul_zero])

private def phaseTwist (z : PhaseTorus) : Fin 3 → ℂ :=
  ![(z.2.toCircle : ℂ), (z.1.toCircle : ℂ), 1]

private theorem phaseTwist_norm (z : PhaseTorus) (d : Fin 3) :
    ‖phaseTwist z d‖ = 1 := by
  fin_cases d <;> simp [phaseTwist, Circle.norm_coe]

private def modePhase {T : RGTorusShape} (η : Mode T) : PhaseTorus :=
  let q := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
  ((η (-(q (1, 0)))).arg, (η (-(q (0, 1)))).arg)

private theorem modePhase_value {T : RGTorusShape} (η : Mode T) (q : ModeSite T) :
    (AddCircle.toCircle ((η q).arg : Phase) : ℂ) = η q := by
  simpa only [phase_toCircle_coe, η.norm_apply, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (η q)

private theorem modeSymbol_phase (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (z : PhaseTorus) (η : Mode T) :
    rgBerezinModeSymbol (Transfer.densityLiquidWeights ρ) (phaseTwist z) η =
      ((Transfer.densityLiquidWeights ρ).a : ℂ) * phaseDispersion ρ (z + modePhase η) := by
  have hg : torusFirstStepModeGauge (phaseTwist z) = 1 := by
    simp [torusFirstStepModeGauge, phaseTwist]
  let q := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
  have hd₀ : q (torusFirstStepModeCoordinates (honeycombOffset 0)) -
      q (torusFirstStepModeCoordinates (honeycombOffset 2)) = q (0, 1) := by
    rw [← map_sub]
    rfl
  have hd₁ : q (torusFirstStepModeCoordinates (honeycombOffset 1)) -
      q (torusFirstStepModeCoordinates (honeycombOffset 2)) = q (1, 0) := by
    rw [← map_sub]
    rfl
  have hw₁ : (Transfer.densityLiquidWeights ρ).a * freeWeights ρ 1 =
      (Transfer.densityLiquidWeights ρ).b := by
    have h := rated_weight ρ 1
    change ‖((Transfer.densityLiquidWeights ρ).b : ℂ)‖ = _ at h
    simpa [abs_of_pos (Transfer.densityLiquidWeights ρ).b_pos] using h.symm
  have hw₂ : (Transfer.densityLiquidWeights ρ).a * freeWeights ρ 2 =
      (Transfer.densityLiquidWeights ρ).c := by
    have h := rated_weight ρ 0
    change ‖((Transfer.densityLiquidWeights ρ).c : ℂ)‖ = _ at h
    simpa [abs_of_pos (Transfer.densityLiquidWeights ρ).c_pos] using h.symm
  have hw₁c := congrArg (fun x : ℝ => (x : ℂ)) hw₁
  have hw₂c := congrArg (fun x : ℝ => (x : ℂ)) hw₂
  push_cast at hw₁c hw₂c
  unfold rgBerezinModeSymbol
  rw [Fin.sum_univ_three]
  change (_ * η (-(q _ - q _)) + _ * η (-(q _ - q _))) +
    _ * η (-(q _ - q _)) = _
  rw [hd₀, hd₁, hg]
  simp [rgBerezinLiquidEdgeWeight, phaseTwist, phaseDispersion, modePhase,
    AddCircle.toCircle_add, Circle.coe_mul, modePhase_value]
  rw [← hw₁c, ← hw₂c,
    show q (1, 0) = (↑((1, 0) : HexCoord) : ModeSite T) from rfl,
    show q (0, 1) = (↑((0, 1) : HexCoord) : ModeSite T) from rfl]
  ring

private theorem mode_card (T : RGTorusShape) :
    Fintype.card (Mode T) = Fintype.card (RGTorusBlackVertex T) := by
  let e : (HexCoord ⧸ rgPeriodLattice T.basis) ≃ RGTorusBlackVertex T :=
    ⟨fun q => ⟨(q, true), rfl⟩, fun q => q.1.1, fun _ => rfl,
      fun q => Subtype.ext (Prod.ext rfl q.2.symm)⟩
  exact Fintype.card_congr
    ((torusFirstStepCharacterModeIndex T).trans ((rgBerezinCoordinateIndex T).trans e))

private theorem phase_product_le_partition (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (z : PhaseTorus) :
    (∏ η : Mode T, ‖phaseDispersion ρ (z + modePhase η)‖) ≤ freeSectorPartition ρ T := by
  have h := matching_det_bound T ρ (phaseTwist z) (phaseTwist_norm z)
  rw [← mode_det_norm_eq, mode_det, norm_prod] at h
  simp only [modeSymbol_phase, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Transfer.densityLiquidWeights ρ).a_pos] at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mode_card] at h
  exact le_of_mul_le_mul_left h (pow_pos (Transfer.densityLiquidWeights ρ).a_pos _)

private theorem phaseMeasure_real_univ :
    phaseMeasure.real Set.univ = (2 * Real.pi) ^ 2 := by
  unfold phaseMeasure Measure.real
  rw [← Set.univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), pow_two]

private theorem phaseLog_integral (ρ : OpenDensitySimplex) :
    ∫ z, Real.log ‖phaseDispersion ρ z‖ ∂phaseMeasure =
      (2 * Real.pi) ^ 2 * freeSectorPressure ρ := by
  let g : PhaseTorus → ℝ := fun z => Real.log ‖phaseDispersion ρ z‖
  have hg : AEStronglyMeasurable g
      (Measure.map phaseLift ((volume.prod volume).restrict momentumSquare)) := by
    rw [phaseLift_preserves.map_eq]
    exact (phaseLog_integrable ρ).aestronglyMeasurable
  have h := integral_map phaseLift_preserves.measurable.aemeasurable hg
  rw [phaseLift_preserves.map_eq] at h
  unfold freeSectorPressure
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]
  simpa only [phaseDispersion_lift, g] using h

/-- The absolute free normalization bound in the proof of Proposition 5.42 [`prop:interacting-central-sector`] follows at every
size by averaging the logarithm of the phase-twisted free determinants. -/
theorem freeSectorPartition_exp_le (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    Real.exp (freeSectorVolume T * freeSectorPressure ρ) ≤ freeSectorPartition ρ T := by
  let g : Mode T → PhaseTorus → ℝ := fun η z => Real.log ‖phaseDispersion ρ (z + modePhase η)‖
  have hpres (η : Mode T) :
      MeasurePreserving (fun z => z + modePhase η) phaseMeasure phaseMeasure :=
    measurePreserving_add_right _ _
  have hg (η : Mode T) : Integrable (g η) phaseMeasure :=
    (hpres η).integrable_comp_of_integrable (phaseLog_integrable ρ)
  have hgi (η : Mode T) :
      ∫ z, g η z ∂phaseMeasure = (2 * Real.pi) ^ 2 * freeSectorPressure ρ := by
    have hm : AEStronglyMeasurable (fun z => Real.log ‖phaseDispersion ρ z‖)
        (Measure.map (fun z => z + modePhase η) phaseMeasure) := by
      rw [(hpres η).map_eq]
      exact (phaseLog_integrable ρ).aestronglyMeasurable
    have h := integral_map (hpres η).measurable.aemeasurable hm
    rw [(hpres η).map_eq] at h
    exact h.symm.trans (phaseLog_integral ρ)
  have hnezero : ∀ᵐ z ∂phaseMeasure, ∀ η : Mode T, phaseDispersion ρ (z + modePhase η) ≠ 0 :=
    ae_all_iff.mpr fun η => (hpres η).quasiMeasurePreserving.ae (phaseDispersion_ae_ne_zero ρ)
  have hpoint : ∀ᵐ z ∂phaseMeasure, (∑ η : Mode T, g η z) ≤
      Real.log (freeSectorPartition ρ T) := by
    filter_upwards [hnezero] with z hz
    rw [show (∑ η : Mode T, g η z) =
        Real.log (∏ η : Mode T, ‖phaseDispersion ρ (z + modePhase η)‖) from
      (Real.log_prod fun η _ => norm_ne_zero_iff.mpr (hz η)).symm]
    exact Real.log_le_log (Finset.prod_pos fun η _ => norm_pos_iff.mpr (hz η))
      (phase_product_le_partition T ρ z)
  have hi := integral_mono_ae (integrable_finsetSum _ fun η _ => hg η)
    (integrable_const (Real.log (freeSectorPartition ρ T))) hpoint
  rw [integral_finsetSum _ (fun η _ => hg η)] at hi
  simp only [hgi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mode_card,
    integral_const, smul_eq_mul, phaseMeasure_real_univ] at hi
  have hmass : 0 < freeSectorPartition ρ T := by
    have hμ : phaseMeasure ≠ 0 := by
      intro hz
      have hvol := phaseMeasure_real_univ
      rw [hz, Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at hvol
      exact (by positivity : 0 < (2 * Real.pi) ^ 2).ne hvol
    have : (ae phaseMeasure).NeBot := ae_neBot.mpr hμ
    obtain ⟨z, hz⟩ := hnezero.exists
    exact (Finset.prod_pos fun η _ => norm_pos_iff.mpr (hz η)).trans_le
      (phase_product_le_partition T ρ z)
  apply (Real.le_log_iff_exp_le hmass).mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * Real.pi) ^ 2)
  unfold freeSectorVolume
  convert hi using 1
  ring

/-- Statement — eq. (5.51) [`eq:canonical-normalization-bound`],
free lower instance used in the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The quantifiers and data are those
of FreeCanonicalNormalizationLowerStatement. The constant and threshold
can be taken to be one and zero.
The proof averages the log determinant over unitary twists, using the
characteristic-polynomial product and Ronkin-pressure method of
Kenyon–Okounkov–Sheffield, §3.2.1–3.2.2.
(R. Kenyon, A. Okounkov, S. Sheffield, Dimers and amoebae, Ann. of Math.
163 (2006), arXiv:math-ph/0311005). -/
theorem freeCanonicalNormalizationLowerStatement : FreeCanonicalNormalizationLowerStatement := by
  intro K hK shapeBound
  refine ⟨1, zero_lt_one, 0, ?_⟩
  intro N hN T hscale hshape counts hk ρ hρ hmatch
  rw [one_mul]
  exact freeSectorPartition_exp_le T ρ

end

end TiltedIsing.Impl.RG

end
