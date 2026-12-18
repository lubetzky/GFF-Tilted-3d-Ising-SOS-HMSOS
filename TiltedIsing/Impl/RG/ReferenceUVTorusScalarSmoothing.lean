-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolution
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # Haar smoothing of a signed scalar displacement measure -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Smooth the signed scalar coefficient before its variation is taken. -/
@[expose] noncomputable def referenceUV_torusSmoothScalarMeasure (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (z : ReferenceUVSquareTorus L) : ℂ :=
  ∫ᵛ x, v (z-x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- The smoothed measure has a measurable bounded density, uniformly
bounded by the supremum of the potential times the signed input mass. -/
theorem referenceUV_torusSmoothScalarMeasure_integrable (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure μ.variation] :
    Integrable (referenceUV_torusSmoothScalarMeasure L v μ) volume := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (p : G × G) := v (p.1-p.2)
  have hF : Measurable F := hv.measurable.comp (measurable_fst.sub measurable_snd)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hm : StronglyMeasurable (referenceUV_torusSmoothScalarMeasure L v μ) :=
    hF.stronglyMeasurable.integral_vectorMeasure_prod_right' (B := B) (ν := μ)
  refine Integrable.of_bound hm.aestronglyMeasurable (K * ‖B‖ * μ.variation.real univ) ?_
  exact Filter.Eventually.of_forall fun z =>
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x =>
      hK (z-x) (Set.mem_univ _))

set_option backward.isDefEq.respectTransparency false in
/-- Convolving a finite scalar measure with the potential measure is
exactly the Haar measure with the signed smoothing density. -/
theorem referenceUV_torusScalarConvolution_eq_smoothDensity (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure μ.variation]
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation] :
    referenceUV_torusScalarConvolution L μ (volume.withDensityᵥ v) =
      volume.withDensityᵥ (referenceUV_torusSmoothScalarMeasure L v μ) := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ρ := (volume : Measure G).withDensityᵥ v
  let m := (volume : Measure G).withDensityᵥ (fun _ => (1 : ℂ))
  let Y := referenceUV_torusSmoothScalarMeasure L v μ
  haveI : (volume : Measure G).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddLeftInvariant
    infer_instance
  have hvI : Integrable v (volume : Measure G) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmv : m.variation = volume := by
    rw [show m = (volume : Measure G).withDensityᵥ (fun _ => (1 : ℂ)) from rfl,
      Measure.variation_withDensityᵥ (integrable_const 1)]
    simp
  haveI : IsFiniteMeasure m.variation := hmv ▸ inferInstance
  have hY : Integrable Y volume := referenceUV_torusSmoothScalarMeasure_integrable L v hv μ
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  ext S hS
  let F : G → ℂ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hFb (u : G) : ‖F u‖ ≤ 1 := by
    by_cases hh : u ∈ S <;> simp [F, hh]
  have : IsFiniteMeasure (referenceUV_torusScalarConvolution L μ ρ).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L μ ρ
  have hread := referenceUV_torusScalarConvolution_pair L μ ρ F hF 1 hFb
  change referenceUV_torusScalarConvolution L μ ρ S = (volume.withDensityᵥ Y) S
  rw [← show (∫ᵛ z, F z ∂[B; referenceUV_torusScalarConvolution L μ ρ]) =
      referenceUV_torusScalarConvolution L μ ρ S by
        rw [VectorMeasure.integral_indicator_const _ hS]; simp [B],
      hread, withDensityᵥ_apply hY hS]
  let J (p : G × G) := F p.2 * v (p.2-p.1)
  have hJ : Measurable J :=
    (hF.comp measurable_snd).mul (hv.measurable.comp (measurable_snd.sub measurable_fst))
  have hJb (p : G × G) : ‖J p‖ ≤ K := by
    rw [show J p = F p.2 * v (p.2-p.1) from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hFb _)).trans (hK _ (Set.mem_univ _))
  have hJI : Integrable J (μ.variation.prod m.variation) :=
    Integrable.of_bound hJ.aestronglyMeasurable K (Filter.Eventually.of_forall hJb)
  have hforward : (∫ᵛ p, J p ∂[B; μ.prod m B]) =
      ∫ᵛ x, (∫ᵛ z, J (x,z) ∂[B; m]) ∂[B; μ] := by
    apply VectorMeasure.integral_prod hJI
    intro a b c
    simp only [B, ContinuousLinearMap.mul_apply']
    ring
  have hbackward : (∫ᵛ p, J p ∂[B; μ.prod m B]) =
      ∫ᵛ z, (∫ᵛ x, J (x,z) ∂[B; μ]) ∂[B; m] := by
    apply VectorMeasure.integral_prod_symm hJI
    intro a b c
    simp only [B, ContinuousLinearMap.mul_apply']
    ring
  have hleft (x : G) : (∫ᵛ y, F (x+y) ∂[B; ρ]) = ∫ᵛ z, J (x,z) ∂[B; m] := by
    let Fx (y : G) := F (x+y)
    let Jx (z : G) := J (x,z)
    have hFx : Measurable Fx := hF.comp (measurable_const.add measurable_id)
    have hJx : Measurable Jx := hJ.comp (measurable_const.prodMk measurable_id)
    have h1 := referenceUV_pair_withDensityᵥ volume v hvI Fx hFx 1 (fun y => hFb (x+y))
    have h2 := referenceUV_pair_withDensityᵥ (volume : Measure G) (fun _ => (1 : ℂ))
      (integrable_const 1) Jx hJx K (fun z => hJb (x,z))
    change (∫ᵛ y, Fx y ∂[B; ρ]) = ∫ᵛ z, Jx z ∂[B; m]
    rw [h1, h2]
    simp only [mul_one]
    rw [← integral_add_left_eq_self Jx x]
    apply integral_congr_ae
    filter_upwards [] with y
    change F (x+y) * v y = F (x+y) * v (x+y-x)
    rw [add_sub_cancel_left]
  change (∫ᵛ x, (∫ᵛ y, F (x+y) ∂[B; ρ]) ∂[B; μ]) = _
  simp_rw [hleft]
  rw [← hforward, hbackward]
  have hinner (z : G) : (∫ᵛ x, J (x,z) ∂[B; μ]) = F z * Y z := by
    have hi : μ.Integrable (fun x => v (z-x)) :=
      Integrable.of_bound (hv.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable K
        (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
    change (∫ᵛ x, F z * v (z-x) ∂[B; μ]) = _
    exact referenceUV_pair_const_mul μ _ hi _
  simp_rw [hinner]
  have hMeas : Measurable (fun z => F z * Y z) := by
    rw [show (fun z => F z * Y z) = (fun z => ∫ᵛ x, J (x,z) ∂[B; μ]) from (funext hinner).symm]
    exact (hJ.stronglyMeasurable.integral_vectorMeasure_prod_left' (B := B) (μ := μ)).measurable
  rw [referenceUV_pair_withDensityᵥ volume (fun _ => 1) (integrable_const 1) _ hMeas _]
  · simp only [mul_one]
    have hInd (z : G) : F z * Y z = S.indicator Y z := by
      by_cases hh : z ∈ S <;> simp [F, hh]
    simp_rw [hInd]
    exact integral_indicator hS
  · intro z
    rw [← hinner]
    exact VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => hJb (x,z))

end TiltedIsing.Impl.RG
