-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBlockWeights
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAttachment
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport

/-! # Eligibility of nonzero revised interaction marks

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]. A block affecting a carrier bond
meets the projected mark closure. A block disjoint from that closure
cancels by pairing the subsets that differ at the block.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "R" => auxiliaryReference S₀
local notation "Face" => U.family.Plaquette (some s)

/-- If a block changes a carrier bond, its expanded window meets the mark footprint. -/
theorem auxiliaryLiftFirstNormalizedBlock_meets_of_change
    (hS : AuxiliarySectorVerticalActive S₀) (B : AuxiliaryLiftFirstNormalizedBlock S₀)
    (x : U.family.Label (some s)) (p : Face)
    (hp : p ∈ U.family.carrier (some s) x)
    (hc : p ∈ auxiliaryLiftFirstNormalizedBlockChange U s B) :
    ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
      (auxiliaryNormalizedMarkFootprint U s (.inr x)) := by
  let X := B.val
  let I := X.history.interface
  let b := InterfaceCylinderPlaquette.liftOne S₀ (U.auxiliaryPlaquetteEquiv s p)
  have test (σ : Cube → Bool) (hσ : CylPeriodic (auxiliaryPeriodMap S₀) σ)
      (hf : (auxiliaryInterfacePlaquettes S₀ σ).Finite) :
      p ∈ interfacePerturbedContactFaces U s σ ↔ IsReferencePlaquette σ b := by
    rw [auxiliaryContactFace_equiv_mem U s σ hf p,
      ← interfaceCylinderPlaquetteProjection_liftOne S₀ (U.auxiliaryPlaquetteEquiv s p)]
    exact auxiliaryInterfacePlaquettes_mem_projection_iff hσ b
  have hR := test R (auxiliaryReference_periodic S₀) (auxiliaryReference_plaquettes_finite S₀)
  have hI := test I X.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s X hS)
  have hb : ¬ (IsReferencePlaquette I b ↔ IsReferencePlaquette R b) := by
    change p ∈ interfacePerturbedContactFaces U s I ∆ interfacePerturbedContactFaces U s R at hc
    rw [Finset.mem_symmDiff, hI, hR] at hc
    tauto
  let v := (plaquetteEdge b.1 b.2).1
  have hends : I b.1 ≠ R b.1 ∨
      I (b.1 + TiltedIsing.unitVec b.2) ≠ R (b.1 + TiltedIsing.unitVec b.2) := by
    by_contra! hn
    apply hb
    change (I b.1 ≠ I (b.1 + TiltedIsing.unitVec b.2)) ↔
      (R b.1 ≠ R (b.1 + TiltedIsing.unitVec b.2))
    rw [hn.1, hn.2]
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S₀ v
  have hqX : cylOrientedFace (auxiliaryPeriodMap S₀) q ∈ auxiliaryLiftFirstExpandedFaces X := by
    have oneEnd (c : Cube) (hd : I c ≠ R c) (hv : v ∈ cubeProjectionTriangles c) :
        cylOrientedFace (auxiliaryPeriodMap S₀) q ∈ auxiliaryLiftFirstExpandedFaces X := by
      obtain ⟨D, hD⟩ := auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint X I
        (Or.inr (Or.inr rfl)) c hd hq hvq hv
      apply Finset.mem_biUnion.mpr
      refine ⟨D, Finset.mem_univ _, ?_⟩
      rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
      exact ⟨q, hD, rfl⟩
    rcases hends with h | h
    · exact oneEnd _ h (plaquette_firstTriangle_mem_both_endpoints b).1
    · exact oneEnd _ h (plaquette_firstTriangle_mem_both_endpoints b).2
  let r := (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S₀ q.1)
  have hr : r ∈ interfacePerturbedContactFaces U s R := by
    rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s _
      (auxiliaryReference_plaquettes_finite S₀)]
    exact ⟨_, ⟨q.1, hq.1, rfl⟩, rfl⟩
  have hp' : (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S₀ b) ∈
      U.family.carrier (some s) x := by
    simpa [b, interfaceCylinderPlaquetteProjection_liftOne] using hp
  refine Finset.not_disjoint_iff.mpr ⟨r, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨cylOrientedFace (auxiliaryPeriodMap S₀) q, hqX, rfl⟩
  · change r ∈ (interfaceContactClosurePattern U (some s)
      (interfacePerturbedContactFaces U s R) x).image Subtype.val
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      auxiliaryFace_meets_label U s q b x hp' hvq⟩, rfl⟩

/-- A disjoint block is irrelevant to the label's Möbius sum. This makes
the overlap-eligibility test automatic for every nonzero interaction activity. -/
theorem auxiliaryLiftFirstNormalizedInteractionWeight_eq_zero_of_disjoint
    (hS : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (J : Finset (AuxiliaryLiftFirstNormalizedBlock S₀)) (x : U.family.Label (some s))
    (B : AuxiliaryLiftFirstNormalizedBlock S₀) (hB : B ∈ J)
    (hd : Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
      (auxiliaryNormalizedMarkFootprint U s (.inr x))) :
    auxiliaryLiftFirstNormalizedInteractionWeight U s t J x = 0 := by
  have hnot (p : Face) (hp : p ∈ U.family.carrier (some s) x) :
      p ∉ auxiliaryLiftFirstNormalizedBlockChange U s B :=
    fun hc => auxiliaryLiftFirstNormalizedBlock_meets_of_change U s hS B x p hp hc hd
  have hm : interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s x) J = 0 := by
    apply interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant _ J B hB
    intro K _
    unfold auxiliaryLiftFirstNormalizedContact
    congr 1
    apply propext
    apply exists_congr
    intro p
    constructor
    · rintro ⟨hc, hp⟩
      refine ⟨?_, hp⟩
      simpa only [Finset.biUnion_insert, Finset.mem_symmDiff, Finset.mem_union, hnot p hp,
        false_or] using hc
    · rintro ⟨hc, hp⟩
      refine ⟨?_, hp⟩
      simpa only [Finset.biUnion_insert, Finset.mem_symmDiff, Finset.mem_union, hnot p hp,
        false_or] using hc
  simp [auxiliaryLiftFirstNormalizedInteractionWeight, hm]

end
end TiltedIsing.Impl.Interface
