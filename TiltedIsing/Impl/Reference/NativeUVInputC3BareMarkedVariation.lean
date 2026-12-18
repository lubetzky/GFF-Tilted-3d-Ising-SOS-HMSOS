-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertexIntegral
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Absolute variation of a selected bare partial-top mark -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The variation of a selected pinned mark is bounded by its absolute
density on the independently restored bare vertices, divided by one
Haar area. This retains every selected output site, including
coincident positions and repeated source labels. -/
theorem nativeUVC3TopBareMarked_haarArea_mul_variation_le
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (a : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) (κ : ℝ) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top M M S H
    let ν := (A.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor j ∘ A.positions)
    let G := ReferenceUVSquareTorus L
    let X (i : Fin (r+q)) := ReferenceUVBareFinVertexSites r q i → ℝ × ℝ
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (a i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    let R (p : (Fin (r+q) → G) × (∀ i, X i)) (k : Fin (2*r+q)) :=
      let z := (nativeUVC3BareFinVertexSiteEquiv r q).symm k
      referenceUV_restoreLift L (p.1 z.1,p.2 z.1) z.2
    (volume : Measure G) Set.univ * (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂ν.variation) ≤
      ∫⁻ p, referenceUV_torusSteinerWeight L κ ((R p) ∘ referenceUV_bareOutputSites s) *
        ‖D (R p)‖ₑ ∂(Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod (Measure.pi μ) := by
  intro A D ν G X μ R
  let u := referenceUV_bareOutputSites s
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  let F (x : ReferenceUVBarePositions r q) := w (x ∘ u) * ‖D x‖ₑ
  let Q (x : ReferenceUVBarePositions r q) := referenceUV_barePotentialDensity L v x * D x
  let ρ := referenceUV_bareHaarOnLift L (u j)
  let outputNonempty : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hw : Measurable w := referenceUV_torusSteinerWeight_measurable L κ
  have hu : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ u) :=
    Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hD : Continuous D := nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top M M S hS H
  have hF : Measurable F := (hw.comp hu).mul hD.measurable.enorm
  have hQ : Integrable Q ρ :=
    nativeUVC3TopBareMarkedDensity_pinned_integrable L hL v hv χ s j top M M S hS H
  have hinv (p : G × ReferenceUVBarePositions r q) : F (referenceUV_restoreLift L p) = F p.2 := by
    have hr : referenceUV_restoreLift L p ∘ u = referenceUV_restoreLift L (p.1, p.2 ∘ u) := rfl
    have hwR : w (referenceUV_restoreLift L p ∘ u) = w (p.2 ∘ u) := by
      rw [hr]
      exact referenceUV_torusSteinerWeight_restore L κ (p.1, p.2 ∘ u)
    unfold F D
    rw [nativeUVC3TopBareMarkedDensity_restoreLift L hL v χ s j top M M S H,
      enorm_mul, referenceUV_liftSign_enorm, one_mul, hwR]
  have hArea := nativeUVC3BareVertexIntegral_eq_pinned L v hv a (u j) F hF hinv
  dsimp only at hArea
  change (volume : Measure G) Set.univ * (∫⁻ y, w y ∂ν.variation) ≤
    ∫⁻ p, F (R p) ∂(Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod (Measure.pi μ)
  rw [hArea]
  apply mul_le_mul' le_rfl
  have hν : ν = (ρ.withDensityᵥ Q).map (fun x => x ∘ u) :=
    nativeUVC3TopSelectedMarkedPushforward_eq_densityPushforward L hL v hv χ s j top M M S hS H
  rw [hν]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map hw hu, Measure.variation_withDensityᵥ hQ,
    lintegral_withDensity_eq_lintegral_mul₀ hQ.aestronglyMeasurable.enorm
      (show AEMeasurable (fun x => w (x ∘ u)) _ from (hw.comp hu).aemeasurable)]
  apply lintegral_congr
  intro x
  unfold Q F
  rw [Pi.mul_apply, enorm_mul, mul_assoc]
  exact congrArg (‖referenceUV_barePotentialDensity L v x‖ₑ * ·) (mul_comm _ _)

end TiltedIsing.Impl.Reference
