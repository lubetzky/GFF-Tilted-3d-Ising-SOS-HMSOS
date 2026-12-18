-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail

/-! # Exact-sector transport for the SOS witness event, with the condition (W) as premise

Counterpart of a module not included in this release with `RGMarkedEnvelopeBounds` in
place of the `RGMarkedWitnessBounds`; the proof uses the record only through its marked
family `W.marked`. The event is written out as `interactingWitnessEvent (W.marked β ξ T hT) x s M.1`,
which is what `coefficientRgMarkedTailEvent` unfolds to.

§4 [`sec:model-grassmann`]. Once the SOS RG slice identifies its
completion and marked event on the physical sector, the finite RG event mass
is the witness probability in the SOS image law.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open scoped Classical BigOperators

noncomputable section

/-- Transport the marked PMF event to the native SOS witness probability
through the sector equivalence and the physical matching partitions. -/
theorem sosInteractingWitnessProbability_eq_coefficientRgEventMass_of_envelopeBounds
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (W : RGMarkedEnvelopeBounds F)
    (n Θ₁ Θ₂ : ℕ+) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n Θ₁ Θ₂)
    (hweight : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1 = physicalSosMatchingPartition β M)
    (hevent : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interactingWitnessEvent (W.marked β ξ T hT) x s
          (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1 ↔
        sosReferenceWitnessEvent β n Θ₁ Θ₂ (rgQuotientVertexEquiv hL x) s M.1.subgraph.edgeSet)
    [Fintype (RGTorusPerfectEdgeMatching T)] :
    sosInteractingWitnessProbability β n Θ₁ Θ₂ (rgQuotientVertexEquiv hL x) s =
      coefficientRgPMFEventMass
        (coefficientRgSectorLaw F hβ hξ T hT (physicalTorusOrientationCounts n Θ₁ Θ₂) hk)
        (fun M => interactingWitnessEvent (W.marked β ξ T hT) x s M.1) := by
  rw [coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds F hβ hξ T hT _ hk W x s]
  let coeff := F.torusCoefficient β ξ T hT
  let k := physicalTorusOrientationCounts n Θ₁ Θ₂
  let S : Set (RGTorusPerfectEdgeMatching T) := {M | (fun i =>
    (M.1.filter (fun e => e.2 = i)).card) = k}
  let e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃ S := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL
  let w (M : RGTorusPerfectEdgeMatching T) := rgTorusPatternCompletion coeff M.1
  let E (M : RGTorusPerfectEdgeMatching T) := interactingWitnessEvent (W.marked β ξ T hT) x s M.1
  have hsector (M : RGTorusPerfectEdgeMatching T) :
      interactingWitnessSectorWeight coeff k M = S.indicator w M := by
    by_cases hM : M ∈ S
    · rw [Set.indicator_of_mem hM]
      exact ite_eq_left hM
    · rw [Set.indicator_of_notMem hM]
      exact ite_eq_right hM
  have hden : (∑' M, interactingWitnessSectorWeight coeff k M) =
      ∑' N : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β N := by
    simp_rw [hsector]
    rw [← tsum_subtype S w, ← e.tsum_eq (fun M : S => w M.1)]
    exact tsum_congr hweight
  have hnum :
      (∑' M, interactingWitnessSectorWeight coeff k M * interactingWitnessIndicator (E M)) =
      ∑' N : RootingVolumeTorusTiling n Θ₁ Θ₂,
        if sosReferenceWitnessEvent β n Θ₁ Θ₂ (rgQuotientVertexEquiv hL x) s N.1.subgraph.edgeSet
        then physicalSosMatchingPartition β N else 0 := by
    have hterm (M : RGTorusPerfectEdgeMatching T) :
        interactingWitnessSectorWeight coeff k M * interactingWitnessIndicator (E M) =
          S.indicator (fun N => w N * interactingWitnessIndicator (E N)) M := by
      rw [hsector]
      by_cases hM : M ∈ S <;> simp [hM]
    simp_rw [hterm]
    rw [← tsum_subtype S (fun M => w M * interactingWitnessIndicator (E M)),
      ← e.tsum_eq (fun M : S => w M.1 * interactingWitnessIndicator (E M.1))]
    apply tsum_congr
    intro N
    change rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
      (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL N).1.1 *
      interactingWitnessIndicator (interactingWitnessEvent (W.marked β ξ T hT) x s
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL N).1.1) = _
    rw [hweight N, propext (hevent N)]
    by_cases h : sosReferenceWitnessEvent β n Θ₁ Θ₂ (rgQuotientVertexEquiv hL x)
      s N.1.subgraph.edgeSet <;> simp [interactingWitnessIndicator, h]
  change sosInteractingWitnessProbability β n Θ₁ Θ₂ (rgQuotientVertexEquiv hL x) s =
    (∑' M, interactingWitnessSectorWeight coeff k M * interactingWitnessIndicator (E M)) /
      (∑' M, interactingWitnessSectorWeight coeff k M)
  rw [hnum, hden]
  rfl

end
end TiltedIsing.Impl.Transfer
end
