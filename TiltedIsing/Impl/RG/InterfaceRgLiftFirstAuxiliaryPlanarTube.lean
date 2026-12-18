-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPattern
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstEnlargementTest
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.Lozenge.GeometryConnectivity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity

/-! # Anchored tubes on an embedded diagonal component -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

private theorem tile_mem_of_sheetAgreement {W : Set HexVertex} {σ τ : Cube → Bool}
    (h : ∀ c, MeetsW W c → σ c = τ c) {e : HexVertex × HexVertex}
    (he : e ∈ surfacePlaquetteImage σ) (h₁ : e.1 ∈ W) (h₂ : e.2 ∈ W) :
    e ∈ surfacePlaquetteImage τ := by
  obtain ⟨⟨⟨c, i⟩, hc⟩, rfl⟩ := he
  have hb : IsWBond W (c, i) := by
    intro v hv
    rcases (mem_projectedPlaquetteTriangles_iff _ _).mp hv with rfl | rfl
    · exact h₁
    · exact h₂
  obtain ⟨hl, hr⟩ := meetsW_of_face hb
  exact ⟨⟨(c, i), (h c hl).symm.trans hc.1, (h _ hr).symm.trans hc.2⟩, rfl⟩

private theorem tube_in_sheet_of_projected_subset {n a b : ℕ+}
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (Φ : Set (HexVertex × HexVertex)) (hΦ : IsPerfectHoneycombMatching Φ)
    (J : StraightRow) (hJ : 0 < J.length) (R : ℝ) (hR : 2 ≤ R)
    (hrow : (J.tiles : Set _) ⊆ Φ) (hroot : (J.tile 0).1 ∈ P.liftComponent root)
    (hsub : projectedTube n a b Φ J R ⊆ (Q : Set _)) :
    ∀ e ∈ straightTube Φ J R, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root := by
  let F := straightTube_finite Φ hΦ J hR
  let T := F.toFinset
  have htile : J.tile 0 ∈ T := F.mem_toFinset.mpr
    (J.tiles_subset_straightTube Φ hrow hR (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hJ, rfl⟩))
  have hsup (v : ↥(triangleSupport T : Set HexVertex)) : v.val ∈ P.liftSupport := by
    change quotientHex _ v.val ∈ P.support
    rw [hQ]
    obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff T v.val).mp v.property
    let q := projectPeriodicTile n a b e
    have ht : q ∈ Q := hsub ⟨e, F.mem_toFinset.mp he, rfl⟩
    have hadj := hΦ.1 e (F.mem_toFinset.mp he).1
    have hp : quotientHex (diagonalLattice n a b) v.val ∈ periodicTileEdge n a b q := by
      rw [periodicTileEdge_project n a b e hadj]
      exact Sym2.mem_iff.mpr (hv.imp (congrArg (quotientHex _)) (congrArg (quotientHex _)))
    exact (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ Q _).mpr
      ⟨q, ht, by simpa only [periodicTileEdge, Sym2.mem_iff] using hp⟩
  let v₀ : ↥(triangleSupport T : Set HexVertex) :=
    ⟨(J.tile 0).1, (mem_triangleSupport_iff T _).mpr ⟨_, htile, Or.inl rfl⟩⟩
  have hall (v : ↥(triangleSupport T : Set HexVertex)) : v.val ∈ P.liftComponent root := by
    obtain ⟨p⟩ := (straightTube_connected Φ hΦ J hJ hR).preconnected v₀ v
    have step {x y : ↥(triangleSupport T : Set HexVertex)}
        (w : (honeycomb.induce (triangleSupport T : Set HexVertex)).Walk x y) :
        x.val ∈ P.liftComponent root → y.val ∈ P.liftComponent root := by
      induction w with
      | nil => exact id
      | cons hxy _ ih =>
        intro hx
        exact ih (liftComponent_closed P root hx (hsup _) hxy)
    exact step p hroot
  intro e he
  have hmem := F.mem_toFinset.mpr he
  exact ⟨hall ⟨_, (mem_triangleSupport_iff T _).mpr ⟨e, hmem, Or.inl rfl⟩⟩,
    hall ⟨_, (mem_triangleSupport_iff T _).mpr ⟨e, hmem, Or.inr rfl⟩⟩⟩

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- A positive-length retained row is anchored by its first tile on the
-- lifted component. In either continuation, projected containment forces
-- the full connected tube onto that component and fixes its planar tiles.
theorem auxiliaryLiftFirst_planarTube_test_of_reference_agreement {n a b : ℕ+}
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (φ ψ : Cube → Bool)
    (hφ : IsPerfectHoneycombMatching (surfacePlaquetteImage φ))
    (hψ : IsPerfectHoneycombMatching (surfacePlaquetteImage ψ))
    (htrace : ∀ c, MeetsW (P.liftComponent root) c → φ c = ψ c)
    (J : StraightRow) (hJ : 0 < J.length) (R : ℝ) (hR : 2 ≤ R)
    (hrow : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ)
    (hrow' : (J.tiles : Set _) ⊆ surfacePlaquetteImage ψ)
    (hroot : (J.tile 0).1 ∈ P.liftComponent root) :
    let A := straightTube (surfacePlaquetteImage φ) J R
    let B := straightTube (surfacePlaquetteImage ψ) J R
    let π := projectPeriodicTile n a b
    (π '' A ⊆ (Q : Set _) ↔ π '' B ⊆ (Q : Set _)) ∧
      (π '' A ⊆ (Q : Set _) →
        A = B ∧ ∀ e ∈ A, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root) := by
  intro A B π
  let W := P.liftComponent root
  have fix {ξ ζ : Cube → Bool}
      (hξ : IsPerfectHoneycombMatching (surfacePlaquetteImage ξ))
      (hζ : IsPerfectHoneycombMatching (surfacePlaquetteImage ζ))
      (htrace : ∀ c, MeetsW W c → ξ c = ζ c)
      (hrow : (J.tiles : Set _) ⊆ surfacePlaquetteImage ξ)
      (hs : π '' straightTube (surfacePlaquetteImage ξ) J R ⊆ (Q : Set _)) :
      straightTube (surfacePlaquetteImage ξ) J R =
        straightTube (surfacePlaquetteImage ζ) J R ∧
      ∀ e ∈ straightTube (surfacePlaquetteImage ξ) J R, e.1 ∈ W ∧ e.2 ∈ W := by
    have hW := tube_in_sheet_of_projected_subset P root Q hQ _ hξ J hJ R hR hrow hroot hs
    refine ⟨?_, hW⟩
    apply (tilingClosure_eq_of_subset_commonSet _ _
      (surfacePlaquetteImage ξ ∩ surfacePlaquetteImage ζ)
      hξ hζ Set.inter_subset_left Set.inter_subset_right
      (rowBallUnion J R) (rowBallUnion_isOpen J R) ?_).symm
    intro e he
    obtain ⟨h₁, h₂⟩ := hW e he
    exact ⟨he.1, tile_mem_of_sheetAgreement htrace he.1 h₁ h₂⟩
  refine ⟨⟨?_, ?_⟩, fix hφ hψ htrace hrow⟩
  · intro h
    have he : A = B := (fix hφ hψ htrace hrow h).1
    rwa [← he]
  · intro h
    have he : B = A := (fix hψ hφ (fun c hc => (htrace c hc).symm) hrow' h).1
    rwa [← he]

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- On the actual auxiliary tiling and an agreeing proper continuation,
-- the deterministic stack enlargement has the same pattern-containment
-- test and, on success, the same complete quotient pattern.
theorem auxiliaryLiftFirst_planarStackEnlargement_test {ι : Type*} [Fintype ι]
    (S : InterfaceMatchingSector)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    (Q : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
    (hQ : P.support = periodicPatternSupport S.n S.Θ₁ S.Θ₂ Q)
    (φ : PlanarFootprintReference)
    (htrace : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (T : Finset (HexVertex × HexVertex))
    (hT : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hW : ∀ e ∈ T, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root)
    (hsub : T.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂) ⊆ Q)
    (hinj : Set.InjOn (projectPeriodicTile S.n S.Θ₁ S.Θ₂) (T : Set _))
    (pieces : ι → StackCoverPiece) (L R : ℝ) (hL : 0 < L) (hR : 2 ≤ R)
    (hrows : ∀ j : ↥(retainedRows pieces L), (retainedRow pieces L j).tiles ⊆ T) :
    let π := projectPeriodicTile S.n S.Θ₁ S.Θ₂
    let A := π '' stackEnlargement (surfacePlaquetteImage φ.spin) T pieces L R
    let B := periodicStackEnlargement S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S))
      (T.image π) pieces L R
    (A ⊆ (Q : Set _) ↔ B ⊆ (Q : Set _)) ∧ (A ⊆ (Q : Set _) → A = B) := by
  intro π A B
  let J := retainedRow pieces L
  let C := (retainedRows pieces L).biUnion (fun i => pieceTiles (pieces i))
  have hc : C ⊆ T := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    let j : ↥(retainedRows pieces L) := ⟨i, hi⟩
    rw [show pieces i = .inr (J j) from retainedRow_piece pieces L j] at he
    exact hrows j he
  have hrem : (rowRemainder T pieces L).image π =
      periodicRowRemainder S.n S.Θ₁ S.Θ₂ (T.image π) pieces L := by
    change (T \ C).image π = _
    rw [Finset.image_sdiff_of_injOn hinj hc, periodicRowRemainder]
    ext q
    simp only [Finset.mem_sdiff]
    apply and_congr_right
    intro _
    apply not_congr
    simp only [C, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨e, ⟨i, hi, he⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      rw [retainedRow_piece pieces L ⟨i, hi⟩] at he ⊢
      simpa only [projectedPieceTiles, Finset.mem_image] using
        (show ∃ u ∈ (retainedRow pieces L ⟨i, hi⟩).tiles,
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ u = projectPeriodicTile S.n S.Θ₁ S.Θ₂ e from ⟨e, he, rfl⟩)
    · rintro ⟨i, hi, hq⟩
      rw [retainedRow_piece pieces L ⟨i, hi⟩] at hq
      simp only [projectedPieceTiles, Finset.mem_image] at hq
      obtain ⟨e, he, rfl⟩ := hq
      exact ⟨e, ⟨i, hi, by rwa [retainedRow_piece pieces L ⟨i, hi⟩]⟩, rfl⟩
  let tube (σ : Cube → Bool) (j : ↥(retainedRows pieces L)) :=
    projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage σ) (J j) R
  let rem : Set (PeriodicTile S.n S.Θ₁ S.Θ₂) := ↑(periodicRowRemainder S.n S.Θ₁ S.Θ₂ (T.image π) pieces L)
  have hA : A = (⋃ j, tube φ.spin j) ∪ rem := by
    change π '' (_ ∪ _) = _
    rw [Set.image_union, Set.image_iUnion, ← Finset.coe_image, hrem]
    rfl
  have hB : B = (⋃ j, tube (auxiliaryReference S) j) ∪ rem := rfl
  have hremSub : rem ⊆ (Q : Set _) := by
    intro q h
    have h' : q ∈ periodicRowRemainder S.n S.Θ₁ S.Θ₂ (T.image π) pieces L := h
    simp only [periodicRowRemainder, Finset.mem_sdiff] at h'
    exact hsub h'.1
  have htest (j : ↥(retainedRows pieces L)) :
      (tube φ.spin j ⊆ (Q : Set _) ↔ tube (auxiliaryReference S) j ⊆ (Q : Set _)) ∧
      (tube φ.spin j ⊆ (Q : Set _) → tube φ.spin j = tube (auxiliaryReference S) j) := by
    have hn : 0 < (J j).length := by
      exact_mod_cast hL.trans_le (retainedRow_length pieces L j)
    have tile₀ : (J j).tile 0 ∈ T :=
      hrows j (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩)
    have hrow (e : HexVertex × HexVertex) (he : e ∈ (J j).tiles) :
        e ∈ surfacePlaquetteImage (auxiliaryReference S) := hT (hrows j he)
    have hrow' (e : HexVertex × HexVertex) (he : e ∈ (J j).tiles) :
        e ∈ surfacePlaquetteImage φ.spin := by
      obtain ⟨h₁, h₂⟩ := hW e (hrows j he)
      exact tile_mem_of_sheetAgreement (fun c hc => (htrace c hc).symm) (hrow e he) h₁ h₂
    obtain ⟨htest, he⟩ := auxiliaryLiftFirst_planarTube_test_of_reference_agreement P root Q hQ
      φ.spin (auxiliaryReference S)
      (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
      (auxiliaryMatchingSurface_perfect S) htrace (J j) hn R hR hrow' hrow (hW _ tile₀).1
    exact ⟨htest, fun h => congrArg (Set.image π) (he h).1⟩
  rw [hA, hB, Set.union_subset_iff, Set.union_subset_iff, Set.iUnion_subset_iff, Set.iUnion_subset_iff]
  refine ⟨⟨fun h => ⟨fun j => (htest j).1.mp (h.1 j), hremSub⟩,
      fun h => ⟨fun j => (htest j).1.mpr (h.1 j), hremSub⟩⟩, ?_⟩
  intro h
  rw [show (⋃ j, tube φ.spin j) = ⋃ j, tube (auxiliaryReference S) j
    from congrArg Set.iUnion (funext fun j => (htest j).2 (h.1 j))]

end
end TiltedIsing.Impl.RG
