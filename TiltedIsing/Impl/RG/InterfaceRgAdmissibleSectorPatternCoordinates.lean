-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Contact-pattern and tile-pattern coordinates on an auxiliary matching -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Subsets of a finite window read as finsets of its subtype. -/
def finsetsSupportedOnEquiv {α : Type*} (W : Finset α) :
    {P : Finset α // P ⊆ W} ≃ Finset (↥W) where
  toFun P := P.val.subtype (· ∈ W)
  invFun P := ⟨P.map (Function.Embedding.subtype (· ∈ W)),
    fun _ h => Finset.property_of_mem_map_subtype P h⟩
  left_inv P := Subtype.ext (Finset.subtype_map_of_mem P.property)
  right_inv P := by
    ext q
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨p, hp, he⟩ => (Subtype.ext he : p = q) ▸ hp, fun h => ⟨q, h, rfl⟩⟩

private theorem finsetsSupportedOnEquiv_disjoint {α : Type*} (W : Finset α)
    (P Q : {P : Finset α // P ⊆ W}) :
    Disjoint (finsetsSupportedOnEquiv W P) (finsetsSupportedOnEquiv W Q) ↔
      Disjoint P.val Q.val := by
  rw [← Finset.disjoint_map (Function.Embedding.subtype (· ∈ W))]
  change Disjoint ((P.val.subtype (· ∈ W)).map _) ((Q.val.subtype (· ∈ W)).map _) ↔ _
  rw [Finset.subtype_map_of_mem P.property, Finset.subtype_map_of_mem Q.property]

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Match" => canonicalMatchingTiles (InterfaceMatchingSector.matching (U.sectorEquiv s))
local notation "Contact" => U.family.Plaquette (some s)

/-- Reference contact faces and the matching tile codes are equivalent. -/
def auxiliaryReferenceContactTileEquiv : ↥Ref ≃ ↥Match :=
  Equiv.ofBijective (fun p => ⟨auxiliaryContactReferenceTile U s p, auxiliaryContactReferenceTile_mem U s p⟩)
    ⟨fun _ _ h => (auxiliaryContactReferenceTile U s).injective (congrArg Subtype.val h), by
      intro t
      obtain ⟨p, hp⟩ := auxiliaryContactReferenceTile_surjOn U s t.val t.property
      exact ⟨p, Subtype.ext hp⟩⟩

/-- Exact change of coordinates from contact patterns on the auxiliary
reference to tile patterns on that same matching (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryReferencePatternTileEquiv :
    {P : Finset Contact // P ⊆ Ref} ≃ {P // P ⊆ Match} :=
  (finsetsSupportedOnEquiv Ref).trans
    ((auxiliaryReferenceContactTileEquiv U s).finsetCongr.trans (finsetsSupportedOnEquiv Match).symm)

/-- The tile-coordinate equivalence maps the contact faces of the given pattern. -/
theorem auxiliaryReferencePatternTileEquiv_val (P : {P : Finset Contact // P ⊆ Ref}) :
    (auxiliaryReferencePatternTileEquiv U s P).val =
      (P.val.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) := by
  change (((P.val.subtype (· ∈ Ref)).map (auxiliaryReferenceContactTileEquiv U s).toEmbedding).map
    (Function.Embedding.subtype (· ∈ Match))) = _
  rw [Finset.map_map]
  rfl

/-- The coordinate change sends contact disjointness to disjointness of the
actual triangles covered by the two patterns (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem auxiliaryReferencePatternTileEquiv_supportDisjoint_iff
    (P Q : {P : Finset Contact // P ⊆ Ref}) :
    let e := auxiliaryReferencePatternTileEquiv U s
    let T := fun P => periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ (e P).val
    Disjoint (T P) (T Q) ↔ Disjoint P.val Q.val := by
  intro e T
  rw [canonicalMatchingTiles_supportDisjoint_iff (S₀).matching
    (e P).val (e Q).val (e P).property (e Q).property]
  let b := finsetsSupportedOnEquiv Ref
  let m := finsetsSupportedOnEquiv Match
  let f := auxiliaryReferenceContactTileEquiv U s
  have hp (A : {P : Finset Contact // P ⊆ Ref}) : m (e A) = (b A).map f.toEmbedding := by
    change m (m.symm (f.finsetCongr (b A))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← finsetsSupportedOnEquiv_disjoint Match (e P) (e Q), hp, hp,
    Finset.disjoint_map, finsetsSupportedOnEquiv_disjoint]

end
end TiltedIsing.Impl.RG
