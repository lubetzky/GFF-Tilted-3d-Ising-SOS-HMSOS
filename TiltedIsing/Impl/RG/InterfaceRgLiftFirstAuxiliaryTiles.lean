-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalizedGas
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTiles
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
import TiltedIsing.Impl.Lozenge.TorusSectors
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Raw torus patterns and the frozen-sector test of the lift-first gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

section Tiles

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "ref" => auxiliaryReference S₀
local notation "Ref" => interfacePerturbedContactFaces U s ref
local notation "Fref" => interfacePerturbedContactFaces U s ref

/-- The expanded window of any actual history lies in the matching's reference tiling. -/
theorem auxiliaryLiftFirstExpandedFaces_contact_subset (X : AuxiliaryInterfaceHistory S₀) :
    auxiliaryWindowContactFaces U s (auxiliaryLiftFirstExpandedFaces X) ⊆ Fref := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨B, _, hqB⟩ := Finset.mem_biUnion.mp hq
  rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] at hqB
  obtain ⟨r, hr, rfl⟩ := hqB
  apply (auxiliaryContactFace_equiv_mem U s ref (auxiliaryReference_plaquettes_finite S₀) _).mpr
  rw [Equiv.apply_symm_apply]
  exact ⟨r.1, hr.1.1, rfl⟩

theorem auxiliaryLiftFirstNormalizedGas_pattern_subset (t : ℝ)
    (c : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    (auxiliaryLiftFirstNormalizedGasData U s t).pattern c ⊆ Fref := by
  intro p hp
  obtain ⟨o, _, hpO⟩ := Finset.mem_biUnion.mp hp
  rcases o with B | m
  · exact auxiliaryLiftFirstExpandedFaces_contact_subset U s B.val hpO
  · exact auxiliaryNormalizedMarkFootprint_subset U s m.1 hpO

/-- The raw support of an auxiliary marked configuration read as torus lozenge tiles.
The witness enlargement is applied to these footprints in the completion geometry. -/
def auxiliaryLiftFirstGasPatternTiles (t : ℝ) (c : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) :=
  (((auxiliaryLiftFirstNormalizedGasData U s t).pattern c).subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)

/-- Every tile of the raw gas support belongs to the same actual matching. -/
theorem auxiliaryLiftFirstGasPatternTiles_subset (t : ℝ) (c : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    auxiliaryLiftFirstGasPatternTiles U s t c ⊆ canonicalMatchingTiles (S₀).matching := by
  intro a ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp ha
  exact auxiliaryContactReferenceTile_mem U s q

/-- Passing to torus tiles preserves the size of the actual raw gas pattern. -/
theorem auxiliaryLiftFirstGasPatternTiles_card (t : ℝ) (c : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    (auxiliaryLiftFirstGasPatternTiles U s t c).card = ((auxiliaryLiftFirstNormalizedGasData U s t).pattern c).card := by
  unfold auxiliaryLiftFirstGasPatternTiles
  rw [Finset.card_map, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ Ref)),
    Finset.subtype_map_of_mem (auxiliaryLiftFirstNormalizedGas_pattern_subset U s t c)]

/-- Separated configurations give disjoint tile sets on the actual torus. -/
theorem auxiliaryLiftFirstGasPatternTiles_disjoint (t : ℝ)
    {a b : (auxiliaryLiftFirstNormalizedGasData U s t).Config}
    (h : Separated (auxiliaryLiftFirstNormalizedGasData U s t).ov a b) :
    Disjoint (auxiliaryLiftFirstGasPatternTiles U s t a) (auxiliaryLiftFirstGasPatternTiles U s t b) := by
  have hd := pattern_disjoint_of_separated (auxiliaryLiftFirstNormalizedGasData U s t) h
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hp
  obtain ⟨v, hv, hf⟩ := Finset.mem_map.mp hq
  have huv := (auxiliaryContactReferenceTile U s).injective (he.trans hf.symm)
  subst v
  exact Finset.disjoint_left.mp hd (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)

end Tiles

/-- When a raw marked configuration contains a history block, every matching
containing its torus pattern is vertically active. The block's original
horizontal reference face survives the expansion and reindexing into torus
tiles (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirstGasPattern_verticalActive_of_block {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s)) (hB : Sum.inl B ∈ g.support)
    (M : HoneycombTorusMatching (diagonalLattice (U.sectorEquiv s).n
      (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hM : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles M) :
    0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ M 2 := by
  let S := U.sectorEquiv s
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  have hUniv : (Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent B.val)) ∈
      auxiliaryLiftFirstExpandedComponents B.val := by rw [B.property]; exact Finset.mem_singleton_self _
  obtain ⟨A, -⟩ := (auxiliaryLiftFirstExpandedComponents_isOverlapPartition B.val).2.1 _ hUniv |>.1
  obtain ⟨x, hx⟩ := auxiliaryLiftFirstExpandedFootprint_contains_horizontalDot B.val hS A
  let r := cylOrientedFace (auxiliaryPeriodMap S) (columnReferenceFace (auxiliaryReference S) x)
  let q := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S r.1)
  have hr : r ∈ auxiliaryLiftFirstExpandedFaces B.val :=
    Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ _, hx⟩
  have hq : q ∈ G.pattern g := by
    apply Finset.mem_biUnion.mpr
    exact ⟨Sum.inl B, hB, Finset.mem_image_of_mem _ hr⟩
  let p : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)) :=
    ⟨q, auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g hq⟩
  have hp : auxiliaryContactReferenceTile U s p ∈ auxiliaryLiftFirstGasPatternTiles U s t g :=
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
theorem auxiliaryLiftFirstGasPattern_only_referenceMarks_of_noVertical {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hweight : (auxiliaryLiftFirstNormalizedGasData U s t).weight g ≠ 0)
    (M : HoneycombTorusMatching (diagonalLattice (U.sectorEquiv s).n
      (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hM : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles M)
    (hzero : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ M 2 = 0) :
    ∀ o ∈ g.support, ∃ a : AuxiliaryReferenceMark U s, o = Sum.inr ⟨Sum.inl a, PUnit.unit⟩ := by
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  have hvalid : G.Valid g := by
    by_contra h
    apply hweight
    exact ite_eq_right h
  have hblock : ∀ B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s), Sum.inl B ∉ g.support :=
    fun B hB => (auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t hS g B hB M hM).ne' hzero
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
