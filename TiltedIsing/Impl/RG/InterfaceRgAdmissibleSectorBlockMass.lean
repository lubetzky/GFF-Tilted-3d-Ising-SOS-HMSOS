-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCoverBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces

/-! # Summing the retained-row budget over actual isolated gas blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "D" => auxiliaryNormalizedGasData U s 0

private theorem auxiliaryHistoryExpandedFaces_tag_true
    (X : AuxiliaryInterfaceHistory S₀) {q : CylOrientedFace (auxiliaryPeriodMap S₀)}
    (hq : q ∈ auxiliaryHistoryExpandedFaces X) : q.2 = true := by
  obtain ⟨B, _, hqB⟩ := Finset.mem_biUnion.mp hq
  rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hqB
  obtain ⟨r, hr, rfl⟩ := hqB
  exact (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) r hr.1).1

private theorem auxiliaryNormalizedBlockFootprint_disjoint_of_compatible
    (B E : AuxiliaryNormalizedBlock S₀) (h : (D).compat B E) :
    Disjoint (auxiliaryNormalizedBlockFootprint U s B) (auxiliaryNormalizedBlockFootprint U s E) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hp
  obtain ⟨q, hq, he'⟩ := Finset.mem_image.mp hq
  have hrq : r.1 = q.1 := (auxiliaryBondOrbitEquiv S₀).injective
    ((U.auxiliaryPlaquetteEquiv s).symm.injective (he.trans he'.symm))
  have htag : r.2 = q.2 :=
    (auxiliaryHistoryExpandedFaces_tag_true U s B.val hr).trans
      (auxiliaryHistoryExpandedFaces_tag_true U s E.val hq).symm
  exact Finset.disjoint_left.mp h hr (Prod.ext hrq htag ▸ hq)

/-- The isolated blocks of an actual valid auxiliary gas term are disjoint
in contact coordinates, so their total footprint size is bounded by
the size of the entire raw marked pattern (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]). -/
theorem auxiliaryGas_blockFootprint_card_sum_le (g : (D).Config) (hg : (D).Valid g) :
    let K := g.support.preimage (fun B : (D).Comp => Sum.inl B) Sum.inl_injective.injOn
    ∑ B ∈ K, (auxiliaryNormalizedBlockFootprint U s B).card ≤ ((D).pattern g).card := by
  intro K
  let F := auxiliaryNormalizedBlockFootprint U s
  have hpair : (K : Set (D).Comp).PairwiseDisjoint F := by
    intro B hB E hE hne
    exact auxiliaryNormalizedBlockFootprint_disjoint_of_compatible U s B E
      (hg.2.1 B E (Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hB))
        (Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hE)) hne)
  rw [← Finset.card_biUnion hpair]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨B, hB, hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨Sum.inl B, Finset.mem_preimage.mp hB, hq⟩

end
end TiltedIsing.Impl.RG
