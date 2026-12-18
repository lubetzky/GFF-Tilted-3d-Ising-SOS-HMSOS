-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
public import TiltedIsing.Impl.RG.CanonicalCompletion
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternNonempty

/-! # Torus tile coordinates of auxiliary gas patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

local instance auxiliaryContactTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance auxiliaryContactVerticesFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))

/-- Read a contact plaquette of the auxiliary reference window on the actual cylinder. -/
def auxiliaryContactReferenceEquiv :
    ↥Ref ≃ {q : InterfaceCylinderPlaquette S₀ // q ∈ auxiliaryInterfacePlaquettes S₀ (auxiliaryReference S₀)} :=
  (U.auxiliaryPlaquetteEquiv s).subtypeEquiv
    (auxiliaryContactFace_equiv_mem U s (auxiliaryReference S₀) (auxiliaryReference_plaquettes_finite S₀))

/-- A reference contact plaquette has a unique black-triangle/orientation code
in its own torus matching. -/
def auxiliaryContactReferenceTile :
    ↥Ref ↪ PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ where
  toFun q :=
    (((auxiliaryReferenceFaceOrbitEquiv S₀).symm (auxiliaryContactReferenceEquiv U s q), true),
      (U.auxiliaryPlaquetteEquiv s q.val).1)
  inj' := by
    intro a b h
    exact (auxiliaryContactReferenceEquiv U s).injective
      ((auxiliaryReferenceFaceOrbitEquiv S₀).symm.injective (congrArg (fun t => t.1.1) h))

/-- The reference contact plaquette projects to a tile in the actual torus matching. -/
theorem auxiliaryContactReferenceTile_mem (q : ↥Ref) :
    auxiliaryContactReferenceTile U s q ∈ canonicalMatchingTiles (S₀).matching := by
  let z := (auxiliaryReferenceFaceOrbitEquiv S₀).symm (auxiliaryContactReferenceEquiv U s q)
  let v := (z, true)
  have hz := congrArg (fun a : {p : InterfaceCylinderPlaquette S₀ //
    p ∈ auxiliaryInterfacePlaquettes S₀ (auxiliaryReference S₀)} => a.val.1)
    ((auxiliaryReferenceFaceOrbitEquiv S₀).apply_symm_apply (auxiliaryContactReferenceEquiv U s q))
  have hz' : (S₀).planeMatching.val (blackVertex z.out) = (U.auxiliaryPlaquetteEquiv s q.val).1 := hz
  have kv : (S₀).planeMatching.val (blackVertex z.out) = (S₀).matching.orientation v := by
    change (S₀).matching.orientation (quotientHex (diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
      (blackVertex z.out)) = _
    change (S₀).matching.orientation (QuotientAddGroup.mk z.out, true) = _
    rw [QuotientAddGroup.out_eq']
  apply Finset.mem_image.mpr
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Prod.ext rfl (kv.symm.trans hz')⟩

/-- The raw support of an auxiliary marked configuration read as torus lozenge tiles.
The witness enlargement is applied to these footprints in the completion geometry. -/
def auxiliaryGasPatternTiles (t : ℝ) (c : (auxiliaryNormalizedGasData U s t).Config) :
    Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) :=
  (((auxiliaryNormalizedGasData U s t).pattern c).subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)

/-- Every tile of the raw gas support belongs to the same actual matching. -/
theorem auxiliaryGasPatternTiles_subset (t : ℝ) (c : (auxiliaryNormalizedGasData U s t).Config) :
    auxiliaryGasPatternTiles U s t c ⊆ canonicalMatchingTiles (S₀).matching := by
  intro a ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp ha
  exact auxiliaryContactReferenceTile_mem U s q

/-- Passing to torus tiles preserves the size of the actual raw gas pattern. -/
theorem auxiliaryGasPatternTiles_card (t : ℝ) (c : (auxiliaryNormalizedGasData U s t).Config) :
    (auxiliaryGasPatternTiles U s t c).card = ((auxiliaryNormalizedGasData U s t).pattern c).card := by
  unfold auxiliaryGasPatternTiles
  rw [Finset.card_map, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ Ref)),
    Finset.subtype_map_of_mem (auxiliaryNormalizedGas_pattern_subset U s t c)]

/-- Separated configurations give disjoint tile sets on the actual torus. -/
theorem auxiliaryGasPatternTiles_disjoint (t : ℝ)
    {a b : (auxiliaryNormalizedGasData U s t).Config}
    (h : Separated (auxiliaryNormalizedGasData U s t).ov a b) :
    Disjoint (auxiliaryGasPatternTiles U s t a) (auxiliaryGasPatternTiles U s t b) := by
  have hd := pattern_disjoint_of_separated (auxiliaryNormalizedGasData U s t) h
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hp
  obtain ⟨v, hv, hf⟩ := Finset.mem_map.mp hq
  have huv := (auxiliaryContactReferenceTile U s).injective (he.trans hf.symm)
  subst v
  exact Finset.disjoint_left.mp hd (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)

/-- In an active sector disjointness of the actual torus patterns is equivalent
to separation on the matching cylinder. -/
theorem auxiliaryGasPatternTiles_disjoint_iff_separated (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    {a b : (auxiliaryNormalizedGasData U s t).Config} :
    Disjoint (auxiliaryGasPatternTiles U s t a) (auxiliaryGasPatternTiles U s t b) ↔
      Separated (auxiliaryNormalizedGasData U s t).ov a b := by
  refine ⟨?_, auxiliaryGasPatternTiles_disjoint U s t⟩
  intro h
  apply separated_of_pattern_disjoint (auxiliaryNormalizedGasData U s t)
    (fun o _ => auxiliaryNormalizedGas_object_foot_nonempty U s t hS o)
  apply Finset.disjoint_left.mpr
  intro p hp hq
  let pRef : ↥Ref := ⟨p, auxiliaryNormalizedGas_pattern_subset U s t a hp⟩
  exact Finset.disjoint_left.mp h
    (Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hp : pRef ∈
      ((auxiliaryNormalizedGasData U s t).pattern a).subtype (· ∈ Ref)))
    (Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hq : pRef ∈
      ((auxiliaryNormalizedGasData U s t).pattern b).subtype (· ∈ Ref)))

/-- The raw patterns of independently inserted groups have disjoint triangle supports. -/
theorem auxiliaryGasPatternTiles_support_disjoint (t : ℝ)
    {a b : (auxiliaryNormalizedGasData U s t).Config}
    (h : Separated (auxiliaryNormalizedGasData U s t).ov a b) :
    Disjoint
      (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ (auxiliaryGasPatternTiles U s t a))
      (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ (auxiliaryGasPatternTiles U s t b)) :=
  (canonicalMatchingTiles_supportDisjoint_iff (S₀).matching _ _
    (auxiliaryGasPatternTiles_subset U s t a) (auxiliaryGasPatternTiles_subset U s t b)).mpr
    (auxiliaryGasPatternTiles_disjoint U s t h)

end
end TiltedIsing.Impl.RG
