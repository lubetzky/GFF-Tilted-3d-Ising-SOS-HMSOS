-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePhysicalSites

/-! # Comparing lifted group components

The joint encoder records the component of a group through a site
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Components contained in a common patch agree when the two preimages agree
on that patch. -/
theorem planarComponent_eq_of_patch {L L' : AddSubgroup HexCoord}
    {S : Set (QuotientHexVertex L)} {S' : Set (QuotientHexVertex L')}
    (A : Set HexVertex) (v : HexVertex)
    (hA : planarComponent L S v ⊆ A)
    (hA' : planarComponent L' S' v ⊆ A)
    (hmem : ∀ x ∈ A, x ∈ planarPreimage L S ↔ x ∈ planarPreimage L' S') :
    planarComponent L S v = planarComponent L' S' v := by
  have transfer {K K' : AddSubgroup HexCoord}
      {T : Set (QuotientHexVertex K)} {T' : Set (QuotientHexVertex K')}
      (hsub : planarComponent K T v ⊆ A)
      (hiff : ∀ x ∈ A, x ∈ planarPreimage K T ↔ x ∈ planarPreimage K' T') :
      planarComponent K T v ⊆ planarComponent K' T' v := by
    intro x hx
    have hv : v ∈ planarComponent K T v := self_mem_planarComponent hx.1
    have hstart := (hiff v (hsub hv)).mp hx.1
    refine ⟨hstart, ?_⟩
    have hp := hx.2
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hp hyz ih =>
      have hy : y ∈ planarComponent K T v := ⟨hx.1, hp⟩
      have hz : z ∈ planarComponent K T v := ⟨hx.1, hp.tail hyz⟩
      exact (ih hy).tail ⟨(hiff y (hsub hy)).mp hyz.1,
        (hiff z (hsub hz)).mp hyz.2.1, hyz.2.2⟩
  exact Set.Subset.antisymm (transfer hA hmem)
    (transfer hA' (fun x hx => (hmem x hx).symm))

/-- Actual geometric groups have the same lifted component when their triangle
sets have the same embedded planar representative and both lifts remain in
that patch. This supplies the planar filter used by the site observation. -/
theorem interfaceGroup_planarComponent_eq_of_common_patch
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (A T : Set HexVertex) (x : ℤ × ℤ) (hT : T ⊆ A)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) A)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) A)
    (hG : interfaceGroupTriangles enl G = quotientHex (diagonalLattice n a b) '' T)
    (hG' : interfaceGroupTriangles enl' G' = quotientHex (diagonalLattice n' a' b') '' T)
    (hc : planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G)
      (blackVertex x) ⊆ A)
    (hc' : planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G')
      (blackVertex x) ⊆ A) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G') (blackVertex x) := by
  apply planarComponent_eq_of_patch A _ hc hc'
  intro v hv
  have mem_iff {L : AddSubgroup HexCoord} (hinj : Set.InjOn (quotientHex L) A) :
      v ∈ planarPreimage L (quotientHex L '' T) ↔ v ∈ T := by
    constructor
    · rintro ⟨w, hw, he⟩
      exact (hinj (hT hw) hv he) ▸ hw
    · intro hvT
      exact ⟨v, hvT, rfl⟩
  rw [hG, hG']
  exact (mem_iff hi).trans (mem_iff hi').symm

/-- A common triangle representative and an injective one-step patch determine
both actual group components. The neighbour condition is the concrete margin
needed to prevent a path from crossing a quotient seam. -/
theorem interfaceGroup_planarComponent_eq_of_embedded_patch
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (A T : Set HexVertex) (x : ℤ × ℤ) (hx : blackVertex x ∈ A) (hT : T ⊆ A)
    (hstar : ∀ u ∈ T, ∀ v, honeycomb.Adj u v → v ∈ A)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) A)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) A)
    (hG : interfaceGroupTriangles enl G = quotientHex (diagonalLattice n a b) '' T)
    (hG' : interfaceGroupTriangles enl' G' = quotientHex (diagonalLattice n' a' b') '' T) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G') (blackVertex x) := by
  have confined {L : AddSubgroup HexCoord} (hinj : Set.InjOn (quotientHex L) A) :
      planarComponent L (quotientHex L '' T) (blackVertex x) ⊆ A := by
    have inT {v : HexVertex} (hv : v ∈ A)
        (hm : v ∈ planarPreimage L (quotientHex L '' T)) : v ∈ T := by
      obtain ⟨w, hw, he⟩ := hm
      exact (hinj (hT hw) hv he) ▸ hw
    intro v hv
    have hs : blackVertex x ∈ T := inT hx hv.1
    have hp := hv.2
    have ht : v ∈ T := by
      induction hp with
      | refl => exact hs
      | @tail u v hp huv ih =>
        exact inT (hstar u (ih ⟨hv.1, hp⟩) v huv.2.2) huv.2.1
    exact hT ht
  apply interfaceGroup_planarComponent_eq_of_common_patch enl enl' G G' A T x hT hi hi' hG hG'
  · rw [hG]
    exact confined hi
  · rw [hG']
    exact confined hi'

end
end TiltedIsing.Impl.Interface
