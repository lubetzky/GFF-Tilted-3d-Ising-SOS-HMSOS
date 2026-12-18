-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCollections

/-! # Transport of torus pattern collections to periodic tiles -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

section
local instance interfaceRgTorusCollectionsVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Reading RG patterns as periodic tiles is injective on connected patterns. -/
theorem interfaceRgTorusPattern_tiles_injective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1) := by
  intro P Q h
  apply Subtype.ext
  exact hmsosRgPattern_injective T n Θ₁ Θ₂ hL h

/-- The torus-to-periodic map preserves disjointness of pattern supports. -/
theorem interfaceRgTorusPattern_disjoint_iff (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P Q : RGTorusPattern T) :
    Disjoint (periodicPatternSupport n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
      (periodicPatternSupport n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL Q.1)) ↔
    Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q) := by
  rw [hmsosRgPattern_support, hmsosRgPattern_support]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (Finset.mem_image.mpr ⟨x, hy, rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hy
    have hab := (rgQuotientVertexEquiv hL).injective he
    exact Finset.disjoint_left.mp h ha (hab ▸ hb)

end

/-- A connected RG pattern belongs to a canonical matching precisely when its
periodic tiles are contained in that matching. -/
theorem interfaceRgTorusPattern_mem_canonical_iff (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (P : RGTorusPattern T) :
    hmsosRgPattern T n Θ₁ Θ₂ hL P.1 ∈ canonicalCompletionPatterns M ↔
      hmsosRgPattern T n Θ₁ Θ₂ hL P.1 ⊆ canonicalMatchingTiles M := by
  classical
  constructor
  · intro h
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,
      hmsosRgPattern_connected T n Θ₁ Θ₂ hL P⟩

section
local instance interfaceRgTorusCollectionsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A disjoint family of RG patterns contained in a matching encodes a canonical collection. -/
theorem interfaceRgTorusCollection_to_canonical (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (C : Finset (RGTorusPattern T))
    (hmem : ∀ P ∈ C, hmsosRgPattern T n Θ₁ Θ₂ hL P.1 ⊆ canonicalMatchingTiles M)
    (hdis : ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q →
      Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q)) :
    C.image (fun P => hmsosRgPattern T n Θ₁ Θ₂ hL P.1) ∈
      canonicalCompletionCollections M := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro R hR
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
    exact (interfaceRgTorusPattern_mem_canonical_iff T n Θ₁ Θ₂ hL M P).mpr (hmem P hP)
  · intro R hR S hS hne
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hS
    apply (interfaceRgTorusPattern_disjoint_iff T n Θ₁ Θ₂ hL P Q).mpr
    exact hdis P hP Q hQ (fun he => hne (congrArg (fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1) he))

/-- Encoding a black-anchored periodic pattern and reading its tiles back recovers it. -/
theorem interfaceRgTorusPattern_edges_roundtrip (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : HmsosPeriodicPattern n Θ₁ Θ₂) :
    hmsosRgPattern T n Θ₁ Θ₂ hL (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL P) = P.1 := by
  ext q
  constructor
  · intro hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r, hr, hre⟩ := (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL P e).mp he
    subst e
    simpa [hmsosRgTile] using hr
  · intro hq
    apply Finset.mem_image.mpr
    refine ⟨hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, P.2 q hq⟩, ?_, ?_⟩
    · exact (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL P _).mpr ⟨q, hq, rfl⟩
    · simp [hmsosRgTile]

/-- Connected periodic patterns remain connected after transport to RG edges. -/
theorem interfaceRgTorusPattern_edges_connected (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : HmsosPeriodicPattern n Θ₁ Θ₂)
    (hP : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P.1 : Set _)).Connected) :
    ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL P) : Set _)).Connected := by
  rw [hmsosPeriodicPatternToRGEdges_support]
  let f := rgQuotientVertexEquiv hL.symm
  let g : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P.1 : Set _)) →g
      ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
        (((periodicPatternSupport n Θ₁ Θ₂ P.1).image f) : Set _)) :=
    { toFun := fun q => ⟨f q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩
      map_rel' := by
        intro q r h
        obtain ⟨i, hi⟩ := h
        refine ⟨i, ?_⟩
        change f r.1 = quotientNeighbor (rgPeriodLattice T.basis) (f q.1) i
        rw [← rgQuotientVertexEquiv_neighbor]
        exact congrArg f hi }
  apply hP.map g
  intro q
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp q.2
  exact ⟨⟨r, hr⟩, Subtype.ext he⟩

/-- A family of tiles from one matching encodes a partial RG matching. -/
theorem interfaceRgTorusPattern_edges_matching (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : HmsosPeriodicPattern n Θ₁ Θ₂) (hP : P.1 ⊆ canonicalMatchingTiles M) :
    IsRGTorusEdgeMatching (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL P) := by
  intro e he f hf hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have heP : hmsosRgTile T n Θ₁ Θ₂ hL e ∈ P.1 := by
    rw [← interfaceRgTorusPattern_edges_roundtrip T n Θ₁ Θ₂ hL P]
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hfP : hmsosRgTile T n Θ₁ Θ₂ hL f ∈ P.1 := by
    rw [← interfaceRgTorusPattern_edges_roundtrip T n Θ₁ Θ₂ hL P]
    exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] at hv hw
  have hv' : rgQuotientVertexEquiv hL v = (hmsosRgTile T n Θ₁ Θ₂ hL e).1 ∨
      rgQuotientVertexEquiv hL v = quotientNeighbor _ (hmsosRgTile T n Θ₁ Θ₂ hL e).1
        (hmsosRgTile T n Θ₁ Θ₂ hL e).2 := by
    rcases hv with hv | hv
    · left; simpa [hmsosRgTile, hmsosPeriodicTileCodeEquiv] using congrArg (rgQuotientVertexEquiv hL) hv
    · right; simpa [hmsosRgTile, hmsosPeriodicTileCodeEquiv, rgTorusEdgeWhiteEndpoint,
        rgQuotientVertexEquiv_neighbor] using congrArg (rgQuotientVertexEquiv hL) hv
  have hw' : rgQuotientVertexEquiv hL v = (hmsosRgTile T n Θ₁ Θ₂ hL f).1 ∨
      rgQuotientVertexEquiv hL v = quotientNeighbor _ (hmsosRgTile T n Θ₁ Θ₂ hL f).1
        (hmsosRgTile T n Θ₁ Θ₂ hL f).2 := by
    rcases hw with hw | hw
    · left; simpa [hmsosRgTile, hmsosPeriodicTileCodeEquiv] using congrArg (rgQuotientVertexEquiv hL) hw
    · right; simpa [hmsosRgTile, hmsosPeriodicTileCodeEquiv, rgTorusEdgeWhiteEndpoint,
        rgQuotientVertexEquiv_neighbor] using congrArg (rgQuotientVertexEquiv hL) hw
  exact hne ((hmsosRgTile_injective T n Θ₁ Θ₂ hL)
    (canonicalMatchingTiles_eq_of_commonTriangle M _ _ (hP heP) (hP hfP) _ hv' hw'))

/-- Every canonical matching pattern is represented by an RG torus pattern. -/
theorem interfaceRgTorusPattern_canonical_surjective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ canonicalCompletionPatterns M) :
    ∃ Q : RGTorusPattern T, hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 = P := by
  have hp := Finset.mem_filter.mp hP
  have hsub : P ⊆ canonicalMatchingTiles M := Finset.mem_powerset.mp hp.1
  let P' : HmsosPeriodicPattern n Θ₁ Θ₂ := ⟨P, fun q hq =>
    (canonicalMatchingTiles_spec M q (hsub hq)).1⟩
  have hn : P.Nonempty := by
    obtain ⟨v⟩ := hp.2.nonempty
    obtain ⟨q, hq, _⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ P v.1).mp v.2
    exact ⟨q, hq⟩
  have he : (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL P').Nonempty := by
    obtain ⟨q, hq⟩ := hn
    exact ⟨hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, P'.2 q hq⟩,
      (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL P' _).mpr ⟨q, hq, rfl⟩⟩
  refine ⟨⟨_, he, interfaceRgTorusPattern_edges_matching T n Θ₁ Θ₂ hL M P' hsub,
    interfaceRgTorusPattern_edges_connected T n Θ₁ Θ₂ hL P' hp.2⟩, ?_⟩
  exact interfaceRgTorusPattern_edges_roundtrip T n Θ₁ Θ₂ hL P'

/-- The unique RG representative of a canonical matching pattern. -/
noncomputable def interfaceRgTorusPatternOfCanonical (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : {P // P ∈ canonicalCompletionPatterns M}) : RGTorusPattern T :=
  Classical.choose (interfaceRgTorusPattern_canonical_surjective T n Θ₁ Θ₂ hL M P.1 P.2)

/-- Reading the RG representative recovers the canonical pattern. -/
theorem interfaceRgTorusPatternOfCanonical_spec (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : {P // P ∈ canonicalCompletionPatterns M}) :
    hmsosRgPattern T n Θ₁ Θ₂ hL (interfaceRgTorusPatternOfCanonical T n Θ₁ Θ₂ hL M P).1 = P.1 :=
  Classical.choose_spec (interfaceRgTorusPattern_canonical_surjective T n Θ₁ Θ₂ hL M P.1 P.2)

/-- Canonical pattern representatives are distinct. -/
theorem interfaceRgTorusPatternOfCanonical_injective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Function.Injective (interfaceRgTorusPatternOfCanonical T n Θ₁ Θ₂ hL M) := by
  intro P Q h
  apply Subtype.ext
  rw [← interfaceRgTorusPatternOfCanonical_spec T n Θ₁ Θ₂ hL M P,
    ← interfaceRgTorusPatternOfCanonical_spec T n Θ₁ Θ₂ hL M Q, h]

/-- Every canonical collection is the encoding of a disjoint RG collection. -/
theorem interfaceRgTorusCollection_canonical_decode (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M) :
    ∃ C : Finset (RGTorusPattern T),
      (∀ Q ∈ C, hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 ⊆ canonicalMatchingTiles M) ∧
      (∀ Q ∈ C, ∀ R ∈ C, Q ≠ R →
        Disjoint (rgTorusPatternSupport Q) (rgTorusPatternSupport R)) ∧
      C.image (fun Q => hmsosRgPattern T n Θ₁ Θ₂ hL Q.1) = F := by
  have hf := Finset.mem_filter.mp hF
  have hm (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ F) :
      P ∈ canonicalCompletionPatterns M := Finset.mem_powerset.mp hf.1 hP
  let f : {P // P ∈ F} → RGTorusPattern T := fun P =>
    interfaceRgTorusPatternOfCanonical T n Θ₁ Θ₂ hL M ⟨P.1, hm P.1 P.2⟩
  have fs (P : {P // P ∈ F}) : hmsosRgPattern T n Θ₁ Θ₂ hL (f P).1 = P.1 :=
    interfaceRgTorusPatternOfCanonical_spec T n Θ₁ Θ₂ hL M ⟨P.1, hm P.1 P.2⟩
  refine ⟨F.attach.image f, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [fs P]
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (hm P.1 P.2)).1
  · intro Q hQ R hR hne
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨P', _, rfl⟩ := Finset.mem_image.mp hR
    apply (interfaceRgTorusPattern_disjoint_iff T n Θ₁ Θ₂ hL (f P) (f P')).mp
    rw [fs P, fs P']
    exact hf.2 P.2 P'.2 (fun h => hne (congrArg f (Subtype.ext h)))
  · ext P
    constructor
    · intro hP
      obtain ⟨Q, hQ, h⟩ := Finset.mem_image.mp hP
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [fs R] at h
      exact h ▸ R.2
    · intro hP
      exact Finset.mem_image.mpr ⟨f ⟨P, hP⟩,
        Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩, fs ⟨P, hP⟩⟩

/-- Encoding RG pattern collections as periodic tile collections is injective. -/
theorem interfaceRgTorusCollection_encoding_injective (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (fun C : Finset (RGTorusPattern T) =>
      C.image (fun P => hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) := by
  exact Finset.image_injective (interfaceRgTorusPattern_tiles_injective T n Θ₁ Θ₂ hL)

end

end
end TiltedIsing.Impl.RG
