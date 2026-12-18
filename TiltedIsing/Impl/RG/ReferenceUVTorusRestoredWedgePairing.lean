-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedWedge
public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Pairing the signed restoration with exterior probes

A marked contribution to a finite exterior coefficient is paired
directly on the Haar-restored chart. The potential and all source
tests are included, with one test per labelled slot.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Test a retained word with a finite-carrier exterior coordinate
and an independently chosen test in each source slot. -/
@[expose] noncomputable def referenceUV_exteriorCoefficientTest {f q d : ℕ}
    (u : Finset (Fin (2*d))) (α : Fin f → Bool × Bool)
    (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d) (φ : Fin q → ℝ × ℝ → ℂ)
    (y : (Fin f ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  (∏ i, φ i (y (.inr i))) *
    (monomialBasis d).coord u
      (ExteriorAlgebra.ιMulti ℂ f (fun i => Q (α i) (y (.inl i))))

private theorem wedge_cast {d t f : ℕ} (h : t = f) (F : Fin f → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ t (fun i => F (Fin.cast h i)) =
      ExteriorAlgebra.ιMulti ℂ f F := by
  cases h
  rfl

/-- The potential-weighted marked density is integrable on the full Haar cell. -/
theorem referenceUV_bareMarkedDensity_fullCell_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let full := Measure.pi fun _ : Fin (2*r+q) =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable (fun x => P x * D x) full := by
  intro P D full
  have hP : Continuous P := by
    unfold P referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    apply hv.comp
    apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
    exact (continuous_apply _).sub (continuous_apply _)
  unfold full
  rw [← Measure.restrict_pi_pi]
  have hD : Continuous D :=
    referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H
  exact (hP.mul hD).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- The signed Haar restoration of one marked coefficient has the
exterior readout used by the complete spatial logarithm. -/
theorem referenceUV_restoreLift_marked_pair_exterior
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2*d))) (s : {s // s ∈ referenceUV_bareSelections r q u.card})
    (j : Fin u.card ⊕ Fin q) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d) (φ : Fin q → ℝ × ℝ → ℂ) :
    let K := referenceUV_bareOutputSites s
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let E := fun (x : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) =>
      let z := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
      Q (referenceUV_bareChirality χ z, decide (z.2.val % 2 = 0)) (x (referenceUV_bareSite z))
    let B := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := fun x => P x * A.markedDensity L hL M h n S H x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (K j))
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let T := referenceUV_exteriorCoefficientTest u (referenceUV_bareRetainedWord χ s) Q φ
    let ν := (m.withDensityᵥ (fun p =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ K) * D p.2)).map
        (fun p => referenceUV_restoreLift L p ∘ K)
    Measurable T → ∀ C : ℝ, (∀ y, ‖T y‖ ≤ C) →
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ x, (P x * ∏ i, φ i (x (referenceUV_bareSource i))) *
        B.markedDensity L hL M h n S H x ∂full := by
  intro K A E B P D m full T ν hT C hC
  have hD : Integrable D full :=
    referenceUV_bareMarkedDensity_fullCell_integrable L hL v hv χ s j M h n S hS H
  have hK : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ K) :=
    Measurable.of_eval fun i => measurable_pi_apply (K i)
  have hν : ν = (full.withDensityᵥ D).map (fun x => x ∘ K) :=
    referenceUV_restoreLift_marked_pushforward L hL v hv χ s j M h n S hS H
  rw [hν, referenceUV_pair_projectedDensity full D hD _ hK T hT C hC]
  apply integral_congr_ae
  filter_upwards with x
  rw [show B.markedDensity L hL M h n S H x = A.markedDensity L hL M h n S H x *
    (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) from
      referenceUV_bareSelectedMarkedDensity_withProbes L hL v χ M h n u E s j S H x]
  have hw : ExteriorAlgebra.ιMulti ℂ B.retainedSlots (M := GeneratorSpace d) (B.retainedProbes x) =
      ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
        Q (referenceUV_bareRetainedWord χ s i) (x (K (.inl i)))) := by
    let hs := (Finset.mem_filter.mp s.property).2.2
    apply (Eq.trans _ (wedge_cast hs _))
    congr 1
  rw [hw]
  change ((∏ i, φ i (x (referenceUV_bareSource i))) * _) * (P x * _) = _
  simp only [Function.comp_apply]
  ring

end TiltedIsing.Impl.RG
