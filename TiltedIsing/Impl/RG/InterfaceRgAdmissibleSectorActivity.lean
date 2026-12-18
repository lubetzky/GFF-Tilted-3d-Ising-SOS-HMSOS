-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTiles
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHorizontalDot
import TiltedIsing.Impl.Lozenge.TorusSectors
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # The vertical activity test transported by an actual gas pattern -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- When a raw marked configuration contains a history block, every matching
containing its torus pattern is vertically active. The block's original
horizontal reference face survives the expansion and reindexing into torus
tiles (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGasPattern_verticalActive_of_block {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock (U.sectorEquiv s)) (hB : Sum.inl B ∈ g.support)
    (M : HoneycombTorusMatching (diagonalLattice (U.sectorEquiv s).n
      (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hM : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles M) :
    0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ M 2 := by
  let S := U.sectorEquiv s
  let G := auxiliaryNormalizedGasData U s t
  have hUniv : (Finset.univ : Finset (AuxiliaryHistoryBaseComponent B.val)) ∈
      auxiliaryHistoryExpandedComponents B.val := by rw [B.property]; exact Finset.mem_singleton_self _
  obtain ⟨A, -⟩ := (auxiliaryHistoryExpandedComponents_isOverlapPartition B.val).2.1 _ hUniv |>.1
  obtain ⟨x, hx⟩ := auxiliaryHistoryExpandedFootprint_contains_horizontalDot B.val hS A
  let r := cylOrientedFace (auxiliaryPeriodMap S) (columnReferenceFace (auxiliaryReference S) x)
  let q := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S r.1)
  have hr : r ∈ auxiliaryHistoryExpandedFaces B.val :=
    Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ _, hx⟩
  have hq : q ∈ G.pattern g := by
    apply Finset.mem_biUnion.mpr
    exact ⟨Sum.inl B, hB, Finset.mem_image_of_mem _ hr⟩
  let p : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)) :=
    ⟨q, auxiliaryNormalizedGas_pattern_subset U s t g hq⟩
  have hp : auxiliaryContactReferenceTile U s p ∈ auxiliaryGasPatternTiles U s t g :=
    Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hq)
  obtain ⟨hblack, horient⟩ := canonicalMatchingTiles_spec M _ (hM hp)
  have hnormal : (auxiliaryContactReferenceTile U s p).2 = 2 := by
    change (U.auxiliaryPlaquetteEquiv s q).1 = 2
    unfold q
    rw [Equiv.apply_symm_apply]
    rfl
  apply Nat.pos_of_ne_zero
  intro hz
  let v := (auxiliaryContactReferenceTile U s p).1
  have hv : v = (v.1, true) := Prod.ext rfl hblack
  apply lozengeCount_zero_no_label S.n S.Θ₁ S.Θ₂ M 2 hz v.1
  rw [← hv]
  exact horient.symm.trans hnormal

/-- A nonzero normalized term whose pattern lies in a vertically inactive
matching consists entirely of reference incidences. An interaction mark
would require a history block of the same term and therefore a horizontal
reference tile in the common pattern (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).

The normalized term is read on the active cylinder `s`.
The common-pattern condition is `hM`. If the second matching has zero
vertical count, every object of a nonzero term is a reference incidence.
This is the zero-vertical part of the anchored-lifting admissibility test. -/
theorem auxiliaryGasPattern_only_referenceMarks_of_noVertical {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (hweight : (auxiliaryNormalizedGasData U s t).weight g ≠ 0)
    (M : HoneycombTorusMatching (diagonalLattice (U.sectorEquiv s).n
      (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hM : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles M)
    (hzero : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ M 2 = 0) :
    ∀ o ∈ g.support, ∃ a : AuxiliaryReferenceMark U s, o = Sum.inr ⟨Sum.inl a, PUnit.unit⟩ := by
  let G := auxiliaryNormalizedGasData U s t
  have hvalid : G.Valid g := by
    by_contra h
    apply hweight
    exact ite_eq_right h
  have hblock : ∀ B : AuxiliaryNormalizedBlock (U.sectorEquiv s), Sum.inl B ∉ g.support :=
    fun B hB => (auxiliaryGasPattern_verticalActive_of_block U s t hS g B hB M hM).ne' hzero
  rintro (B | ⟨a | x, J⟩) ho
  · exact (hblock B ho).elim
  · cases J
    exact ⟨a, rfl⟩
  · obtain ⟨B, hB⟩ := J.property.1
    have hBg : g (Sum.inl B) ≠ 0 := hvalid.2.2 ⟨Sum.inr x, J⟩
      (Finsupp.mem_support_iff.mp ho) B hB
    exact (hblock B (Finsupp.mem_support_iff.mpr hBg)).elim

end
end TiltedIsing.Impl.RG
