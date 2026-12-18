-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartStack
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargementPeriod
import TiltedIsing.Impl.RG.PeriodicMarkedWitnesses

/-! # Reference faces carried by the same embedded stack

The finite-torus enlargement in §4 [`sec:model-grassmann`] carries reference faces
through their lozenge edges. On a common embedded patch a carried face
is determined by membership of its unquotiented tile in the stack.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem faceCarried_iff_tile_mem_of_reference
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (W : Finset (PeriodicTile n a b))
    (hW : (W : Set (PeriodicTile n a b)) ⊆
      projectPeriodicTile n a b '' surfacePlaquetteImage φ.1)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1) :
    InterfaceFaceCarriedBy (periodicTilePattern n a b W)
      (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q) ↔
      faceTile n a b q ∈ W := by
  let s : SosStackCoverTile n a b φ :=
    ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q, ⟨q, hq, rfl⟩⟩
  let target := faceTile n a b q
  have htarget : target.1.2 = true :=
    projectPeriodicTile_black n a b _ (plaquetteEdge_adj _ _)
  have hwhite (t : PeriodicTile n a b) (ht : t.1.2 = true) :
      (quotientNeighbor (diagonalLattice n a b) t.1 t.2).2 = false := by
    simp [quotientNeighbor, ht]
  constructor
  · rintro ⟨edge, he, hcar⟩
    simp only [periodicTilePattern, Finset.mem_image] at he
    obtain ⟨t, ht, rfl⟩ := he
    obtain ⟨e, ⟨p, rfl⟩, hpt⟩ := hW ht
    have hblack : t.1.2 = true := by
      rw [← hpt]
      exact projectPeriodicTile_black n a b _ (plaquetteEdge_adj _ _)
    have hb := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := a) (Θ₂ := b) q t.1).mp
      (hcar t.1 (by simp [periodicTileEdge, Sym2.mem_iff]))
    let w := quotientNeighbor (diagonalLattice n a b) t.1 t.2
    have hw := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := a) (Θ₂ := b) q w).mp
      (hcar w (by simp [w, periodicTileEdge, Sym2.mem_iff]))
    change t.1 ∈ periodicTileEdge n a b target at hb
    change quotientNeighbor (diagonalLattice n a b) t.1 t.2 ∈
      periodicTileEdge n a b target at hw
    have hb' : t.1 = target.1 := by
      rcases (show t.1 = target.1 ∨ t.1 =
          quotientNeighbor (diagonalLattice n a b) target.1 target.2 from by
          simpa only [periodicTileEdge, Sym2.mem_iff] using hb) with h | h
      · exact h
      · have hc := congrArg Prod.snd h
        rw [hblack, hwhite target htarget] at hc
        cases hc
    have hw' : quotientNeighbor (diagonalLattice n a b) t.1 t.2 =
        quotientNeighbor (diagonalLattice n a b) target.1 target.2 := by
      rcases (show quotientNeighbor (diagonalLattice n a b) t.1 t.2 = target.1 ∨
          quotientNeighbor (diagonalLattice n a b) t.1 t.2 =
            quotientNeighbor (diagonalLattice n a b) target.1 target.2 from by
          simpa only [periodicTileEdge, Sym2.mem_iff] using hw) with h | h
      · have hc := congrArg Prod.snd h
        rw [hwhite t hblack, htarget] at hc
        cases hc
      · exact h
    have heq : t = target := periodicTileEdge_injective_black hblack htarget (by
      unfold periodicTileEdge
      rw [hb', show quotientNeighbor (diagonalLattice n a b) target.1 t.2 =
        quotientNeighbor (diagonalLattice n a b) target.1 target.2 by simpa only [hb'] using hw'])
    change target ∈ W
    rwa [← heq]
  · intro ht
    apply carried_of_tile_mem (hφ := hφ) s
    rw [tileMap_eq_faceTile (hφ := hφ) s hq rfl]
    exact ht

/-- The physical face carried by an embedded projected witness is read directly
on the common planar stack. -/
theorem interfaceFaceCarriedBy_iff_of_embedded_stack
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (Q S : Set (HexVertex × HexVertex)) (hQ : Q ⊆ surfacePlaquetteImage φ.1)
    (hS : S ⊆ Q) (hinj : Set.InjOn (projectPeriodicTile n a b) Q)
    (W : Finset (PeriodicTile n a b))
    (hW : (W : Set (PeriodicTile n a b)) = projectPeriodicTile n a b '' S)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1)
    (ht : SosLocalPlanarHistory.faceTile q ∈ Q) :
    (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈
        interfacePositiveBudgetReferencePatch n a b φ ∧
      InterfaceFaceCarriedBy (periodicTilePattern n a b W)
        (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q)) ↔
      SosLocalPlanarHistory.faceTile q ∈ S := by
  have hmem : quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈
      interfacePositiveBudgetReferencePatch n a b φ := by
    change _ ∈ (interfacePositiveBudgetReferencePatch n a b φ :
      Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    rw [interfacePositiveBudgetReferencePatch_coe]
    exact ⟨q, hq, rfl⟩
  rw [and_iff_right hmem, faceCarried_iff_tile_mem_of_reference hφ W
    (by rw [hW]; exact Set.image_mono (hS.trans hQ)) q hq]
  change projectPeriodicTile n a b (SosLocalPlanarHistory.faceTile q) ∈
    (W : Set (PeriodicTile n a b)) ↔ _
  rw [hW]
  constructor
  · rintro ⟨e, he, heq⟩
    exact hinj (hS he) ht heq ▸ he
  · intro h
    exact ⟨_, h, rfl⟩

/-- If the two actual stack outputs are projections of a common embedded
planar stack, their witness enlargements agree on every common chart face.
Existence of each low-cost witness supplies its own periodic presentation
and fatness clauses (§4 [`sec:model-grassmann`]). -/
theorem interfaceWitnessEnlargement_mem_iff_of_embedded_stack
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) (β : ℝ)
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (Q : Set (HexVertex × HexVertex))
    (hQ : Q ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1)
    (hQ' : Q ⊆ surfacePlaquetteImage (interfaceReferenceSurface M').1)
    (hinj : Set.InjOn (projectPeriodicTile n a b) Q)
    (hinj' : Set.InjOn (projectPeriodicTile n' a' b') Q)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces (interfaceReferenceSurface M).1)
    (hq' : q ∈ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (ht : SosLocalPlanarHistory.faceTile q ∈ Q)
    (hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card)
    (hexcess : interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B')
    (hpattern : quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈
        interfaceExpandedComponentPattern M B ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') q ∈
        interfaceExpandedComponentPattern M' B')
    (hex : InterfaceExpandedComponentLowCost β M B →
      (∃ W, InterfaceWitnessAt U β M B W) ∧ (∃ W', InterfaceWitnessAt V β M' B' W'))
    (hstack : InterfaceExpandedComponentLowCost β M B →
      ∃ S ⊆ Q,
        periodicStackEnlargement n a b (surfacePlaquetteImage (interfaceReferenceSurface M).1)
          (familyTiles B) (fun i : ↥(familyPieces B) => i.1) (historyLength β) (historyRadius β) =
            projectPeriodicTile n a b '' S ∧
        periodicStackEnlargement n' a' b' (surfacePlaquetteImage (interfaceReferenceSurface M').1)
          (familyTiles B') (fun i : ↥(familyPieces B') => i.1) (historyLength β) (historyRadius β) =
            projectPeriodicTile n' a' b' '' S) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈ interfaceWitnessEnlargement U β M B ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') q ∈ interfaceWitnessEnlargement V β M' B' := by
  apply interfaceWitnessEnlargement_mem_iff_of_period_correspondence U V β M M' B B'
    _ _ hcard hexcess hpattern
  intro hl
  obtain ⟨⟨W, hW⟩, W', hW'⟩ := hex hl
  obtain ⟨S, hS, hs, hs'⟩ := hstack hl
  refine ⟨W, W', hW, hW', ?_⟩
  exact (interfaceFaceCarriedBy_iff_of_embedded_stack (sosPhysicalImageReference_monotone M)
    Q S hQ hS hinj W (hW.2.1.construction.trans hs) q hq ht).trans
    (interfaceFaceCarriedBy_iff_of_embedded_stack (sosPhysicalImageReference_monotone M')
      Q S hQ' hS hinj' W' (hW'.2.1.construction.trans hs') q hq' ht).symm

/-- Every physical face carried by a projected stack is the projection of
a reference face whose tile belongs to the stack. -/
theorem interfaceCarriedFaces_eq_image_of_stack
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
    (S : Set (HexVertex × HexVertex)) (hS : S ⊆ SosLocalPlanarHistory.faceTile '' A)
    (W : Finset (PeriodicTile n a b))
    (hW : (W : Set (PeriodicTile n a b)) = projectPeriodicTile n a b '' S) :
    {q | q ∈ interfacePositiveBudgetReferencePatch n a b φ ∧
      InterfaceFaceCarriedBy (periodicTilePattern n a b W) q} =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
        {p ∈ A | SosLocalPlanarHistory.faceTile p ∈ S} := by
  let q := quotientOrientedFace (tiltedTorusQuotientCarrier n a b)
  have hcover : (W : Set (PeriodicTile n a b)) ⊆
      projectPeriodicTile n a b '' surfacePlaquetteImage φ.1 := by
    rw [hW]
    apply Set.image_mono
    intro t ht
    obtain ⟨p, hp, rfl⟩ := hS ht
    exact ⟨⟨p.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ p (hA hp)).2⟩, rfl⟩
  have hread (p : OrientedReferenceFace) (hp : p ∈ orientedReferenceFaces φ.1) :
      InterfaceFaceCarriedBy (periodicTilePattern n a b W) (q p) ↔
        faceTile n a b p ∈ W := faceCarried_iff_tile_mem_of_reference hφ W hcover p hp
  ext f
  constructor
  · rintro ⟨hf, hfc⟩
    have href : f ∈ interfacePositiveBudgetReferencePatch n a b φ := hf
    change f ∈ (interfacePositiveBudgetReferencePatch n a b φ : Set _) at href
    rw [interfacePositiveBudgetReferencePatch_coe] at href
    obtain ⟨p, hp, rfl⟩ := href
    have ht : faceTile n a b p ∈ (W : Set (PeriodicTile n a b)) := (hread p hp).mp hfc
    rw [hW] at ht
    obtain ⟨t, htS, ht⟩ := ht
    obtain ⟨u, hu, rfl⟩ := hS htS
    let P : SosStackCoverTile n a b φ := ⟨q p, ⟨p, hp, rfl⟩⟩
    let R : SosStackCoverTile n a b φ := ⟨q u, ⟨u, hA hu, rfl⟩⟩
    have he : R = P := sosStackCoverTileToPeriodicTile_injective (hφ := hφ) (by
      rw [tileMap_eq_faceTile (hφ := hφ) R (hA hu) rfl,
        tileMap_eq_faceTile (hφ := hφ) P hp rfl]
      exact ht)
    exact ⟨u, ⟨hu, htS⟩, congrArg Subtype.val he⟩
  · rintro ⟨p, hp, rfl⟩
    have href : q p ∈ (interfacePositiveBudgetReferencePatch n a b φ : Set _) := by
      rw [interfacePositiveBudgetReferencePatch_coe]
      exact ⟨p, hA hp.1, rfl⟩
    refine ⟨href, (hread p (hA hp.1)).mpr ?_⟩
    change faceTile n a b p ∈ (W : Set (PeriodicTile n a b))
    rw [hW]
    exact ⟨_, hp.2, rfl⟩

end
end TiltedIsing.Impl.Interface
