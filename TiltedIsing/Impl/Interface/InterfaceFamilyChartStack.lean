-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyRowRemainder
import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClasses
import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest

/-! # The actual family stack in a common embedded pattern

Statement (conditional transport, the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
If the expanded family tiles have a common planar lift, and actual retained
rows match by class and by a common lift of their tiles, then the two
deterministic stack enlargements are projections of one planar set. The
common patch contains the planar row lifts and their tube closures. The same
comparison preserves the six individual classes, the exceptional counts and
the row remainder. The chart hypotheses are proof inputs for this helper.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section
local instance chartStackTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

private theorem familyChartStack_oneSide
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (L R : ℝ)
    (Q : Set (HexVertex × HexVertex))
    (inj : Set.InjOn (projectPeriodicTile n a b) Q)
    (U : Set (HexVertex × HexVertex)) (hU : U ⊆ Q)
    (hbase : (familyTiles B : Set _) = projectPeriodicTile n a b '' U)
    (A : Set (StraightRow × (Fin 3 × Fin 3)))
    (hA : ∀ k ∈ A, (k.1.tiles : Set (HexVertex × HexVertex)) ⊆ Q)
    (hAφ : ∀ k ∈ A, (k.1.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1)
    (hf : ∀ J, Sum.inr J ∈ familyPieces B → L ≤ (J.length : ℝ) →
      ∃ k ∈ A, k.2 = rowClass J ∧
        J.tiles.image (projectPeriodicTile n a b) = k.1.tiles.image (projectPeriodicTile n a b))
    (hb : ∀ k ∈ A, ∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧
      k.2 = rowClass J ∧
      J.tiles.image (projectPeriodicTile n a b) = k.1.tiles.image (projectPeriodicTile n a b)) :
    let pieces := fun j : ↥(familyPieces B) => j.1
    let C := fun r : Fin 3 × Fin 3 =>
      ⋃ k ∈ A, ⋃ (_ : k.2 = r), straightTube (surfacePlaquetteImage φ.1) k.1 R
    let D := U \ (⋃ k ∈ A, (k.1.tiles : Set (HexVertex × HexVertex)))
    (∀ r, (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
      (retainedRow pieces L) r R : Set _) = projectPeriodicTile n a b '' C r) ∧
    (periodicRowRemainder n a b (familyTiles B) pieces L : Set _) =
      projectPeriodicTile n a b '' D := by
  let pieces := fun j : ↥(familyPieces B) => j.1
  let project := projectPeriodicTile n a b
  let E := ⋃ k ∈ A, (k.1.tiles : Set (HexVertex × HexVertex))
  have hE : E ⊆ Q := by
    intro t ht
    obtain ⟨k, hk, ht⟩ := Set.mem_iUnion₂.mp ht
    exact hA k hk ht
  have hproject (i : ↥(retainedRows pieces L)) (k : StraightRow × (Fin 3 × Fin 3)) (hk : k ∈ A)
      (he : (retainedRow pieces L i).tiles.image project = k.1.tiles.image project) :
      projectedTube n a b (surfacePlaquetteImage φ.1) (retainedRow pieces L i) R =
        projectedTube n a b (surfacePlaquetteImage φ.1) k.1 R :=
    sosSmallLocality_projectedTube_eq_of_tileImage_eq (physicalFootprintReference φ hφ) _ _ R
      (familyPieces_rows B i.1.2 (retainedRow_piece pieces L i)).1 (hAφ k hk) he
  have hrow (i : ↥(retainedRows pieces L)) :
      Sum.inr (retainedRow pieces L i) ∈ familyPieces B := by
    rw [← retainedRow_piece pieces L i]
    exact i.1.2
  have hex (J : StraightRow) (hJ : Sum.inr J ∈ familyPieces B) (hL : L ≤ (J.length : ℝ)) :
      ∃ i : ↥(retainedRows pieces L), retainedRow pieces L i = J :=
    (familyPieces_retainedRow_iff B L J).mpr
      ⟨(familyPieces_row_mem_iff B J).mp hJ, hL⟩
  constructor
  · intro r
    simp only [projectedTubeClassTiles, Set.Finite.coe_toFinset]
    ext t
    change t ∈ project '' tubeClass (surfacePlaquetteImage φ.1)
      (retainedRow pieces L) Finset.univ r R ↔ _
    simp only [tubeClass, Set.image_iUnion, Set.mem_iUnion, Finset.mem_univ,
      exists_const]
    constructor
    · rintro ⟨i, hc, ht⟩
      obtain ⟨k, hk, hkclass, he⟩ := hf _ (hrow i) (retainedRow_length pieces L i)
      refine ⟨k, hk, hkclass.trans hc, ?_⟩
      change t ∈ projectedTube n a b (surfacePlaquetteImage φ.1) k.1 R
      rw [← hproject i k hk he]
      exact ht
    · rintro ⟨k, hk, hkr, ht⟩
      obtain ⟨J, hJ, hL, hc, he⟩ := hb k hk
      obtain ⟨i, hi⟩ := hex J hJ hL
      have he' : (retainedRow pieces L i).tiles.image project = k.1.tiles.image project :=
        hi.symm ▸ he
      refine ⟨i, ?_, ?_⟩
      · rw [hi]
        exact hc.symm.trans hkr
      · change t ∈ projectedTube n a b (surfacePlaquetteImage φ.1) (retainedRow pieces L i) R
        rw [hproject i k hk he']
        exact ht
  · change (periodicRowRemainder n a b (familyTiles B) pieces L : Set _) =
      project '' (U \ E)
    have hcovered (t : PeriodicTile n a b) :
        (∃ z ∈ B, ∃ J : StraightRow, Sum.inr J ∈ atomPieces z ∧ L ≤ (J.length : ℝ) ∧
          t ∈ projectedPieceTiles n a b (.inr J)) ↔ t ∈ project '' E := by
      constructor
      · rintro ⟨a, ha, J, hJ, hL, ht⟩
        obtain ⟨k, hk, _, he⟩ := hf J ((familyPieces_row_mem_iff B J).mpr ⟨a, ha, hJ⟩) hL
        have ht' : t ∈ k.1.tiles.image project := by
          rw [← he]
          simpa only [projectedPieceTiles, Finset.mem_image] using ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht'
        exact ⟨x, Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨J, hJ, hL, _, he⟩ := hb k hk
        obtain ⟨a, ha, hJa⟩ := (familyPieces_row_mem_iff B J).mp hJ
        have ht : project x ∈ J.tiles.image project :=
          he.symm ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
        exact ⟨a, ha, J, hJa, hL, by
          simpa only [projectedPieceTiles, Finset.mem_image] using ht⟩
    ext t
    change t ∈ periodicRowRemainder n a b (familyTiles B) pieces L ↔ _
    rw [familyRowRemainder_mem_iff, ← Finset.mem_coe, hbase, hcovered]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun he => hn ⟨x, he, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, he⟩
      exact hnot (inj (hE hy) (hU hx) he ▸ hy)

/-- The deterministic enlargement on each chart is the image of one planar
stack, with identical lifted classes and remainders. -/
theorem interfaceFamilyStack_transport_of_matched_rows
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (L R : ℝ) (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1)
    (hQψ : (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)))
    (hinj' : Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)))
    (U : Set (HexVertex × HexVertex)) (hU : U ⊆ (Q : Set (HexVertex × HexVertex)))
    (hbase : (familyTiles B : Set _) = projectPeriodicTile n a b '' U)
    (hbase' : (familyTiles B' : Set _) = projectPeriodicTile n' a' b' '' U)
    (hrows :
      let M := fun J J' : StraightRow => ∃ K : StraightRow,
        J.tiles.image (projectPeriodicTile n a b) = K.tiles.image (projectPeriodicTile n a b) ∧
        J'.tiles.image (projectPeriodicTile n' a' b') = K.tiles.image (projectPeriodicTile n' a' b') ∧
        rowClass J = rowClass J' ∧ (K.tiles : Set (HexVertex × HexVertex)) ⊆ (Q : Set (HexVertex × HexVertex)) ∧
        straightTube (surfacePlaquetteImage φ.1) K R ⊆ (Q : Set (HexVertex × HexVertex))
      (∀ J, Sum.inr J ∈ familyPieces B → L ≤ (J.length : ℝ) →
        ∃ J', Sum.inr J' ∈ familyPieces B' ∧ L ≤ (J'.length : ℝ) ∧ M J J') ∧
      (∀ J', Sum.inr J' ∈ familyPieces B' → L ≤ (J'.length : ℝ) →
        ∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧ M J J')) :
    let p := fun i : ↥(familyPieces B) => i.1
    let p' := fun i : ↥(familyPieces B') => i.1
    ∃ C : (Fin 3 × Fin 3) → Set (HexVertex × HexVertex), ∃ D : Set (HexVertex × HexVertex),
      (∀ r, (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
          (retainedRow p L) r R : Set _) = projectPeriodicTile n a b '' C r ∧
        (projectedTubeClassTiles n' a' b' (surfacePlaquetteImage ψ.1)
          (retainedRow p' L) r R : Set _) = projectPeriodicTile n' a' b' '' C r) ∧
      (∀ r, ({t ∈ (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
          (retainedRow p L) r R : Set (PeriodicTile n a b)) | t.2 = r.2}).encard =
        ({t ∈ (projectedTubeClassTiles n' a' b' (surfacePlaquetteImage ψ.1)
          (retainedRow p' L) r R : Set (PeriodicTile n' a' b')) | t.2 = r.2}).encard) ∧
      (periodicRowRemainder n a b (familyTiles B) p L : Set _) = projectPeriodicTile n a b '' D ∧
      (periodicRowRemainder n' a' b' (familyTiles B') p' L : Set _) = projectPeriodicTile n' a' b' '' D ∧
      let W := (⋃ i : Fin 6, C (sixTubeClassPair i)) ∪ D
      W ⊆ (Q : Set (HexVertex × HexVertex)) ∧
      periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B) p L R =
        projectPeriodicTile n a b '' W ∧
      periodicStackEnlargement n' a' b' (surfacePlaquetteImage ψ.1) (familyTiles B') p' L R =
        projectPeriodicTile n' a' b' '' W := by
  let A : Set (StraightRow × (Fin 3 × Fin 3)) := {k |
    (k.1.tiles : Set (HexVertex × HexVertex)) ⊆ (Q : Set (HexVertex × HexVertex)) ∧
      straightTube (surfacePlaquetteImage φ.1) k.1 R ⊆ (Q : Set (HexVertex × HexVertex)) ∧
      (∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧ k.2 = rowClass J ∧
        J.tiles.image (projectPeriodicTile n a b) =
          k.1.tiles.image (projectPeriodicTile n a b)) ∧
      (∃ J', Sum.inr J' ∈ familyPieces B' ∧ L ≤ (J'.length : ℝ) ∧ k.2 = rowClass J' ∧
        J'.tiles.image (projectPeriodicTile n' a' b') =
          k.1.tiles.image (projectPeriodicTile n' a' b'))}
  have hside1 : ∀ J, Sum.inr J ∈ familyPieces B → L ≤ (J.length : ℝ) →
      ∃ k ∈ A, k.2 = rowClass J ∧ J.tiles.image (projectPeriodicTile n a b) =
        k.1.tiles.image (projectPeriodicTile n a b) := by
    intro J hJ hL
    obtain ⟨J', hJ', hL', K, hk, hk', hc, hK, ht⟩ := hrows.1 J hJ hL
    exact ⟨(K, rowClass J), ⟨hK, ht, ⟨J, hJ, hL, rfl, hk⟩, ⟨J', hJ', hL', hc, hk'⟩⟩, rfl, hk⟩
  have hside2 : ∀ J', Sum.inr J' ∈ familyPieces B' → L ≤ (J'.length : ℝ) →
      ∃ k ∈ A, k.2 = rowClass J' ∧ J'.tiles.image (projectPeriodicTile n' a' b') =
        k.1.tiles.image (projectPeriodicTile n' a' b') := by
    intro J' hJ' hL'
    obtain ⟨J, hJ, hL, K, hk, hk', hc, hK, ht⟩ := hrows.2 J' hJ' hL'
    exact ⟨(K, rowClass J'), ⟨hK, ht, ⟨J, hJ, hL, hc.symm, hk⟩, ⟨J', hJ', hL', rfl, hk'⟩⟩, rfl, hk'⟩
  obtain ⟨hc, hd⟩ := familyChartStack_oneSide B L R (Q : Set (HexVertex × HexVertex)) hinj U hU hbase A
    (fun _ h => h.1) (fun _ h => h.1.trans hQφ) hside1 (fun _ h => h.2.2.1)
  obtain ⟨hc', hd'⟩ := familyChartStack_oneSide B' L R (Q : Set (HexVertex × HexVertex)) hinj' U hU hbase' A
    (fun _ h => h.1) (fun _ h => h.1.trans hQψ) hside2 (fun _ h => h.2.2.2)
  let C := fun r : Fin 3 × Fin 3 =>
    ⋃ k ∈ A, ⋃ (_ : k.2 = r), straightTube (surfacePlaquetteImage φ.1) k.1 R
  let D := U \ ⋃ k ∈ A, (k.1.tiles : Set (HexVertex × HexVertex))
  have hC (r : Fin 3 × Fin 3) : C r ⊆ (Q : Set (HexVertex × HexVertex)) := by
    intro t ht
    obtain ⟨k, hk, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨_, ht⟩ := Set.mem_iUnion.mp ht
    exact hk.2.1 ht
  have hclose (r : Fin 3 × Fin 3) :
      (⋃ k ∈ A, ⋃ (_ : k.2 = r), straightTube (surfacePlaquetteImage ψ.1) k.1 R) = C r := by
    apply Set.iUnion_congr
    intro k
    apply Set.iUnion_congr
    intro hk
    apply Set.iUnion_congr
    intro _
    exact tilingClosure_eq_of_subset_commonPattern _ _
      (monotoneSurface_isPerfectMatching φ.1 (physicalFootprintReference φ hφ).monotone
        (physicalFootprintReference φ hφ).ends).2
      (monotoneSurface_isPerfectMatching ψ.1 (physicalFootprintReference ψ hψ).monotone
        (physicalFootprintReference ψ hψ).ends).2 Q hQφ hQψ _
      (rowBallUnion_isOpen k.1 R) hk.2.1
  simp only [hclose] at hc'
  refine ⟨C, D, fun r => ⟨hc r, hc' r⟩, ?_, hd, hd', ?_, ?_, ?_⟩
  · intro r
    rw [hc r, hc' r]
    have hfilter {m u v : ℕ+} :
        {t ∈ projectPeriodicTile m u v '' C r | t.2 = r.2} =
          projectPeriodicTile m u v '' {t ∈ C r | edgeOrientation t.1 t.2 = r.2} := by
      ext t
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ho⟩
        exact ⟨x, ⟨hx, ho⟩, rfl⟩
      · rintro ⟨x, ⟨hx, ho⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, ho⟩
    rw [hfilter, hfilter, (hinj.mono (fun _ ht => hC r ht.1)).encard_image,
      (hinj'.mono (fun _ ht => hC r ht.1)).encard_image]
  · exact Set.union_subset (Set.iUnion_subset fun i => hC (sixTubeClassPair i))
      (fun _ hx => hU hx.1)
  · rw [periodicStackEnlargement_class_decomposition, Set.image_union, Set.image_iUnion, hd]
    simp only [hc]
    rfl
  · rw [periodicStackEnlargement_class_decomposition, Set.image_union, Set.image_iUnion, hd']
    simp only [hc']
    rfl

end
end TiltedIsing.Impl.Interface
