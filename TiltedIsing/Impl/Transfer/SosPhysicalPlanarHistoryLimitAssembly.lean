-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryReferenceMarginal
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # Winding-independent SOS code limit and its Palm section -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- Along an admissible winding, every finite marginal of the
unconditioned SOS code converges in total variation. -/
def SosHistoryLocalTV (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint)
    (n a b : ℕ → ℕ+) (Q : ProbabilityMeasure SosHistoryJointRecord) : Prop :=
  ∀ I : Finset SosHistoryJointIndex,
    Tendsto (fun k => jointLimitTV
      ((sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o :
        Measure SosHistoryJointRecord).map I.restrict)
      ((Q : Measure SosHistoryJointRecord).map I.restrict)) atTop (𝓝 0)

/-- Weak convergence of the actual horizontal-face-conditioned
SOS code law along a winding. -/
def SosHistoryPalmConverges (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint)
    (n a b : ℕ → ℕ+) (Q : ProbabilityMeasure SosHistoryJointRecord) : Prop :=
  Tendsto (fun k => conditionProbabilityMeasure
    (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
    sosHistoryRecordPalmEvent) atTop (𝓝 (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent))

/-- The local convergence and Palm conclusions at a single common
joint law, with simultaneous coherence. -/
structure SosHistoryJointPalmLimitAt (β θ₁ θ₂ : ℝ) (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint)
    (Q : ProbabilityMeasure SosHistoryJointRecord) : Prop where
  coherent : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β
  palmMarginal : (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent).map sosHistoryJointReference =
    (sosPhysicalPalmMatchingLimit L).map hmsosDiagonalMatchingObservation
  localTV : ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
    SosHistoryLocalTV β hβ o n a b Q
  palmConverges : ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
    SosHistoryPalmConverges β hβ o n a b Q

private theorem sosHistoryJointPalmLimitAt_of_convergence
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (o : DiagonalPoint) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (ht : ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
      SosHistoryLocalTV β hβ o n a b Q)
    (hfail : ∀ A : Finset HexVertex, Tendsto (fun k =>
      (sosHistoryVolumeWindowLaw (n := n k) (a := a k) (b := b k) β hβ o A ∅).real
        (Set.univ ×ˢ {SosPlanarHistoryObservation.failed})) atTop (𝓝 0)) :
    SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q := by
  have hweak : Tendsto (fun k => sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
      atTop (𝓝 Q) := sosHistoryCode_tendsto_of_cylinderTV (ht n a b hw)
  have hp := sosHistoryRecordPalmEvent_positive_of_source hβ L hL o n a b hw Q hweak
  have hm := sosHistoryJointLimit_referenceMarginal hβ L hL o n a b hw Q hweak
  exact ⟨sosHistoryJointLimit_coherent_of_windowLimits hβ o n a b Q hweak hfail,
    sosHistoryJointLimit_conditionedReferenceMarginal L Q hm hp, ht,
    fun n a b hw => sosHistoryVolumePalmLimit_of_cylinderTV hβ L hL o n a b hw Q (ht n a b hw)⟩

/-- The finite-window and horizontal-face conclusions of the SOS
diagonal history limit. The chosen joint law also
has coherent finite planar lists on one common almost-sure event
and the exact SOS Palm tiling marginal after conditioning. -/
theorem sosHistoryJointPalmLimit_of_source
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint,
      ∃! Q : ProbabilityMeasure SosHistoryJointRecord, SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q := by
  obtain ⟨βj, hβj, hj⟩ := sosHistoryVolumeJointLimit_of_source hlocal hθ₁ hθ₂
  obtain ⟨βw, _, hwindow⟩ := sosHistoryVolumeWindowLimits_of_source hlocal hθ₁ hθ₂
  refine ⟨max βj βw, hβj.trans_le (le_max_left _ _), fun β hβge hβ L hL o => ?_⟩
  obtain ⟨μ, ⟨hμ, htv⟩, hu⟩ := hj β ((le_max_left _ _).trans hβge) hβ L hL o
  let Q : ProbabilityMeasure SosHistoryJointRecord := ⟨μ, hμ⟩
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨Q, sosHistoryJointPalmLimitAt_of_convergence hβ L hL o Q n a b hw htv ?_, ?_⟩
  · intro A
    obtain ⟨ν, ⟨hν, hz, ht⟩, _⟩ := hwindow β ((le_max_right _ _).trans hβge) hβ L hL o A ∅
    let := hν
    rw [← hz]
    exact sosHistoryRealEvent_tendsto_of_tv _ ν (ht n a b hw) _
  · intro R hR
    apply Subtype.ext
    exact hu (R : Measure SosHistoryJointRecord) ⟨R.property, hR.localTV⟩

/-- Use the proved mixed envelopes to obtain the local-history and
Palm limits from the exact SOS interacting witness-tail output and
the source's diagonal reference-limit clause. -/
theorem sosHistoryJointPalmLimit_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint,
      ∃! Q : ProbabilityMeasure SosHistoryJointRecord, SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q :=
  sosHistoryJointPalmLimit_of_source
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail) hθ₁ hθ₂

end
end TiltedIsing.Impl.Transfer
end
