-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarCandidateConnected

/-! # Simultaneous transport of the candidate-family tests

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the common support chart preserves both connectedness
of every candidate and compatibility between distinct candidates. The
enlargement and shared-lozenge overlap tests are separate obligations.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance chartCandidateFamilySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance chartCandidateFamilySupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _

/-- All individual connectedness tests agree under the actual simultaneous
family projection. -/
theorem chartFamilyProject_connected_iff {n Θ₁ Θ₂ : ℕ+}
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U) :
    (∀ D ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
      PeriodicSupportConnected D) ↔
    (∀ S ∈ F, IsPlanarDefectSupport S) := by
  classical
  constructor
  · intro h S hS
    exact (periodicSupportConnected_image_iff S (hU.mono (hF S hS))).mp
      (h _ ((mem_chartFamilyProject _ F _).mpr ⟨S,hS,rfl⟩))
  · intro h D hD
    obtain ⟨S,hS,rfl⟩ := (mem_chartFamilyProject _ F _).mp hD
    exact (periodicSupportConnected_image_iff S (hU.mono (hF S hS))).mpr (h S hS)

/-- Compatibility of every pair of distinct family members agrees, with
injectivity of the support-family map preventing merged candidates. -/
theorem chartFamilyProject_compatible_iff {n Θ₁ Θ₂ : ℕ+}
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U) :
    (∀ D ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
      ∀ E ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
        D ≠ E → periodicMixedCompatible D E) ↔
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ footprintIncompatible S T) := by
  classical
  constructor
  · intro h S hS T hT hne
    apply (periodicMixedCompatible_image_iff U S T hU (hF S hS) (hF T hT)).mp
    apply h _ ((mem_chartFamilyProject _ F _).mpr ⟨S,hS,rfl⟩) _ ((mem_chartFamilyProject _ F _).mpr ⟨T,hT,rfl⟩)
    intro he
    exact hne (chartSupport_image_injective _ U hU.injOn_support (hF S hS) (hF T hT) he)
  · intro h D hD E hE hne
    obtain ⟨S,hS,rfl⟩ := (mem_chartFamilyProject _ F _).mp hD
    obtain ⟨T,hT,rfl⟩ := (mem_chartFamilyProject _ F _).mp hE
    apply (periodicMixedCompatible_image_iff U S T hU (hF S hS) (hF T hT)).mpr
    apply h S hS T hT
    intro he
    exact hne (congrArg (Finset.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) he)

end
end TiltedIsing.Impl.RG

