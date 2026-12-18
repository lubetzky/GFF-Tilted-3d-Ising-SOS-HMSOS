-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticMass
public import TiltedIsing.Impl.Reference.GMT20UVFourierMesh
import TiltedIsing.Impl.RG.ReferenceDensityTorusFourierIntegration
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # The pinned two-field kinetic coefficient on the native shell

The first field is the minus-colour probe in the transported convention.
With displacement measured from that field to the second one, the retained
test has positive Fourier phase. The inverse kernel is therefore inserted
at the negative of the displacement (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem probePhase_mul_opposite (L : ℝ) (n k : ℤ × ℤ) (y : ℝ × ℝ) :
    twoPointFourierPhase (adaptedMode L n) (-y) *
      twoPointFourierPhase (adaptedMode L k) y =
        referenceDensityTorusCharacter L (n-k) (referenceUV_toSquareTorus L y) := by
  rw [referenceDensityTorusCharacter_onLift, twoPointFourierPhase, twoPointFourierPhase,
    ← Complex.exp_add]
  unfold referenceDensityTorusDifferencePhase
  congr 1
  simp only [dot, adaptedMode, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- On the central Haar cell the sampled inverse kernel has exactly
the input symbol at every retained frequency, with its antiperiodic
phase. The radius used for the inverse sum can include extra modes. -/
theorem torusProbeKernel_fourier_at_mode (c L : ℝ) [Fact (0 < L)]
    (m : ℝ × ℝ → ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    (∫ y in Metric.closedBall (0 : ℝ × ℝ) (L/2),
      twoPointFourierPhase (adaptedMode L n) (-y) * torusProbeKernel c L m y) =
      m (adaptedMode L n) := by
  classical
  have hL : 0 < L := Fact.out
  let μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let F (k : ℤ × ℤ) (y : ℝ × ℝ) :=
    m (adaptedMode L k) *
      referenceDensityTorusCharacter L (n-k) (referenceUV_toSquareTorus L y)
  have hF (k) : Continuous (F k) := continuous_const.mul
    ((referenceDensityTorusCharacter_continuous L (n-k)).comp
      (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)))
  have hterm (y : ℝ × ℝ) :
      twoPointFourierPhase (adaptedMode L n) (-y) * torusProbeKernel c L m y =
        ((L ^ 2)⁻¹ : ℝ) • ∑ k ∈ irModes c L, F k y := by
    unfold torusProbeKernel
    rw [← mul_assoc, mul_comm (twoPointFourierPhase _ _) _, mul_assoc, Finset.mul_sum]
    simp only [Complex.real_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show Complex.exp (Complex.I * (momentumPairing (adaptedMode L k) y : ℂ)) =
      twoPointFourierPhase (adaptedMode L k) y from rfl, mul_left_comm, probePhase_mul_opposite]
  simp_rw [hterm, integral_smul]
  rw [integral_finsetSum _ (fun k _ => (hF k).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℝ × ℝ) (L/2)))]
  have hpair (k) : (∫ y, F k y ∂μ) =
      m (adaptedMode L k) * (if n = k then (L : ℂ)^2 else 0) := by
    dsimp only [F]
    rw [integral_const_mul]
    have hpres : MeasurePreserving (referenceUV_toSquareTorus L) μ volume :=
      referenceUV_squareCell_measurePreserving L
    rw [← integral_map hpres.measurable.aemeasurable
      ((referenceDensityTorusCharacter_continuous L (n-k)).aestronglyMeasurable),
      hpres.map_eq, referenceDensityTorusCharacter_integral]
    simp only [sub_eq_zero]
  change ((L ^ 2)⁻¹ : ℝ) • (∑ k ∈ irModes c L, ∫ y, F k y ∂μ) = _
  simp only [hpair, mul_ite, mul_zero, Finset.sum_ite_eq, hn, ite_true,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

/-- Pinned two-field positions with displacement `-y` from the first
field to the second. -/
@[expose] def nativeCenteredKineticPositions (y : ℝ × ℝ) : (Fin 2 ⊕ Fin 0) → ℝ × ℝ :=
  Sum.elim (Fin.cons 0 (Fin.cons (-y) Fin.elim0)) Fin.elim0

private theorem kineticPositions_measurable : Measurable nativeCenteredKineticPositions := by
  apply Measurable.of_eval
  intro i
  rcases i with i | i
  · fin_cases i
    · exact measurable_const
    · exact measurable_neg
  · exact Fin.elim0 i

private theorem kineticKernel_continuous (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    Continuous (torusProbeKernel c L m) := by
  unfold torusProbeKernel momentumPairing
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)

/-- A multiplier in pinned two-field positions. Its single nonzero
ordering matches the positive Fourier phase on the second slot. -/
@[expose] noncomputable def pinnedKineticCoefficient (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  ((volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))).withDensityᵥ
    (torusProbeKernel c L m)).map nativeCenteredKineticPositions

private theorem kineticKernel_integrable (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    Integrable (torusProbeKernel c L m)
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))) :=
  (kineticKernel_continuous c L m).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : ℝ × ℝ) (L/2))

/-- The pinned coefficient has finite variation at every period. -/
theorem pinnedKineticCoefficient_finite (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    IsFiniteMeasure (pinnedKineticCoefficient c L m).variation := by
  unfold pinnedKineticCoefficient
  let μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let f := torusProbeKernel c L m
  have hF : Integrable f μ := kineticKernel_integrable c L m
  have : IsFiniteMeasure (μ.withDensityᵥ f).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    refine ⟨?_⟩
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hasFiniteIntegral_iff_enorm.mp hF.2
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

/-- Fourier pairing of the pinned kinetic block recovers the multiplier
at the indicated mode. -/
theorem pinnedKineticCoefficient_fourier {c L : ℝ} [Fact (0 < L)] (m : ℝ × ℝ → ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    let displacement (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    twoPointFourier ((pinnedKineticCoefficient c L m).map displacement)
      (adaptedMode L n) = m (adaptedMode L n) := by
  intro displacement
  let μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hdisp : Measurable displacement := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hm := kineticKernel_integrable c L m
  have hφ : Continuous (twoPointFourierPhase (adaptedMode L n)) := by
    unfold twoPointFourierPhase dot
    fun_prop
  have hnorm (y : ℝ × ℝ) : ‖twoPointFourierPhase (adaptedMode L n) y‖ ≤ 1 := by
    simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  unfold twoPointFourier pinnedKineticCoefficient
  have hmap :
      ((μ.withDensityᵥ (torusProbeKernel c L m)).map nativeCenteredKineticPositions).map displacement =
        (μ.withDensityᵥ (torusProbeKernel c L m)).map
          (displacement ∘ nativeCenteredKineticPositions) := by
    apply VectorMeasure.ext
    intro A hA
    rw [VectorMeasure.map_apply _ hdisp hA,
      VectorMeasure.map_apply _ kineticPositions_measurable (hdisp hA),
      VectorMeasure.map_apply _ (hdisp.comp kineticPositions_measurable) hA]
    rfl
  change (∫ᵛ x, _ ∂[ContinuousLinearMap.mul ℝ ℂ;
    ((μ.withDensityᵥ (torusProbeKernel c L m)).map nativeCenteredKineticPositions).map displacement]) = _
  rw [hmap, referenceUV_pair_projectedDensity μ _ hm _ (hdisp.comp kineticPositions_measurable)
    _ hφ.measurable 1 hnorm]
  simpa [Function.comp_def, displacement, nativeCenteredKineticPositions] using
    torusProbeKernel_fourier_at_mode c L m n hn

/-- The pinned mass can be estimated directly on the central Haar cell.
The variation comparison keeps the one free displacement and introduces
no period-area factor. -/
theorem pinnedKineticCoefficient_weightedMass_le (c L : ℝ) (m : ℝ × ℝ → ℂ)
    (W : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ x, W x ∂(pinnedKineticCoefficient c L m).variation) ≤
      ∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L/2),
        W (nativeCenteredKineticPositions y) * ‖torusProbeKernel c L m y‖ₑ := by
  let μ := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let f := torusProbeKernel c L m
  change (∫⁻ x, W x ∂((μ.withDensityᵥ f).map nativeCenteredKineticPositions).variation) ≤ _
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map hW kineticPositions_measurable, Measure.variation_withDensityᵥ
    (kineticKernel_integrable c L m)]
  have H := lintegral_withDensity_eq_lintegral_mul μ
    (kineticKernel_continuous c L m).measurable.enorm (hW.comp kineticPositions_measurable)
  exact H.trans (lintegral_congr fun _ => mul_comm _ _)

end TiltedIsing.Impl.Reference.Packet7R1
