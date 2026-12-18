-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ExactSectorPatternCoordinates

/-! # Canonical coefficients for the finite pattern algebra

The torus interaction of §4.1 [`sec:history-image-law`] is indexed in the fixed
bipartite coordinates. Disconnected partial matchings have zero
coefficient, because the source interaction sums connected patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical
local instance algebraCoordinateSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance algebraCoordinateTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The source connected-pattern condition in finite coordinates,
§4.1.1 [`sec:canonical-extension`]. -/
def ExactSectorConnectedPattern {n Θ₁ Θ₂ : ℕ+}
    (P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂)) : Prop :=
  ((honeycombTorus n Θ₁ Θ₂).induce
    (periodicPatternSupport n Θ₁ Θ₂ (exactSectorPatternTiles n Θ₁ Θ₂ P.1) : Set _)).Connected

/-- Actual canonical coefficient transported into the finite algebra.
The zero on disconnected patterns extends the source connected-pattern
sum to the pattern algebra's full partial-matching index set. -/
def exactSectorCoordinateCoefficient (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂)) : ℂ :=
  if ExactSectorConnectedPattern P then
    ((canonicalCoefficients K hK β hR (exactSectorPatternTiles n Θ₁ Θ₂ P.1)).1.toReal : ℂ)
  else 0

/-- A connected source pattern has a tile. -/
theorem exactSector_connected_nonempty {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) : P.Nonempty := by
  by_contra hn
  have hz := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨v⟩ := hc.nonempty
  have hv := v.property
  simp [hz,periodicPatternSupport] at hv

/-- Good coordinate collections are precisely the source collections:
all members are connected, contained in the matching, and have disjoint
triangle supports. -/
def ExactSectorGoodCollection {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (C : Finset (BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))) : Prop :=
  IsAllowedBipartitePatternFamily (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) C ∧
    ∀ P ∈ C, ExactSectorConnectedPattern P

/-- Send a good coordinate collection to the original canonical
matching collection, retaining all triangle-disjointness tests. -/
theorem exactSectorGoodCollection_image {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (C : Finset (BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂)))
    (hC : ExactSectorGoodCollection M C) :
    C.image (fun P => exactSectorPatternTiles n Θ₁ Θ₂ P.1) ∈
      canonicalCompletionCollections M := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
  · intro T hT
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hT
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr
      (exactSectorPatternTiles_subset_matching n Θ₁ Θ₂ M P (hC.1 P hP).1),hC.2 P hP⟩
  · intro T hT U hU hne
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hU
    exact (exactSectorPatternTiles_disjoint n Θ₁ Θ₂ M P Q
      (hC.1 P hP).1 (hC.1 Q hQ).1).mp
        ((hC.1 P hP).2 Q hQ (fun he => hne
          (congrArg (fun T => exactSectorPatternTiles n Θ₁ Θ₂ T.1) he)))

/-- Every member of an original matching collection is connected and
contained in that matching. -/
theorem exactSectorCollection_member {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ F) :
    P ⊆ canonicalMatchingTiles M ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
  have hp := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hP
  exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

/-- Pull back an original matching collection, using the actual
coordinate inverse on each of its nonempty partial matchings. -/
def exactSectorCollectionPreimage {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M) :
    Finset (BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂)) :=
  F.attach.image (fun P => exactSectorPatternFromTiles n Θ₁ Θ₂ M P.1
    (exactSector_connected_nonempty P.1 (exactSectorCollection_member M F hF P.1 P.2).2)
    (exactSectorCollection_member M F hF P.1 P.2).1)

/-- Every member of the pulled-back collection recovers its original tile set. -/
theorem exactSectorCollectionPreimage_member {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M)
    (P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))
    (hP : P ∈ exactSectorCollectionPreimage M F hF) :
    PatternContainedInMatching P (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) ∧
      exactSectorPatternTiles n Θ₁ Θ₂ P.1 ∈ F := by
  obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hP
  refine ⟨exactSectorPatternFromTiles_contained n Θ₁ Θ₂ M T.1 _ _,?_⟩
  rw [exactSectorPatternFromTiles_image]
  exact T.2

/-- Pullback is surjective on the original canonical collections. -/
theorem exactSectorCollectionPreimage_image {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M) :
    (exactSectorCollectionPreimage M F hF).image
      (fun P => exactSectorPatternTiles n Θ₁ Θ₂ P.1) = F := by
  apply Finset.Subset.antisymm
  · intro T hT
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hT
    exact (exactSectorCollectionPreimage_member M F hF P hP).2
  · intro T hT
    let P := exactSectorPatternFromTiles n Θ₁ Θ₂ M T
      (exactSector_connected_nonempty T (exactSectorCollection_member M F hF T hT).2)
      (exactSectorCollection_member M F hF T hT).1
    refine Finset.mem_image.mpr ⟨P,?_,exactSectorPatternFromTiles_image n Θ₁ Θ₂ M T _ _⟩
    exact Finset.mem_image.mpr ⟨⟨T,hT⟩,Finset.mem_attach _ _,rfl⟩

/-- The coordinate inverse preserves the complete good-collection test. -/
theorem exactSectorCollectionPreimage_good {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
    (hF : F ∈ canonicalCompletionCollections M) :
    ExactSectorGoodCollection M (exactSectorCollectionPreimage M F hF) := by
  have hm := exactSectorCollectionPreimage_member M F hF
  constructor
  · intro P hP
    refine ⟨(hm P hP).1,?_⟩
    intro Q hQ hne
    apply (exactSectorPatternTiles_disjoint n Θ₁ Θ₂ M P Q (hm P hP).1 (hm Q hQ).1).mpr
    exact (Finset.mem_filter.mp hF).2 (hm P hP).2 (hm Q hQ).2
      (fun he => hne (exactSectorPatternTiles_injective n Θ₁ Θ₂ he))
  · intro P hP
    exact (exactSectorCollection_member M F hF _ (hm P hP).2).2

/-- The coordinate disjoint-pattern polynomial is exactly the finite
canonical collection sum, with the actual coefficient at every member. -/
theorem exactSectorCoordinatePolynomial_eq_sum
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    bipartitePatternPolynomial (exactSectorCoordinateCoefficient K hK β hR)
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
      ∑ F ∈ canonicalCompletionCollections M,
        ∏ P ∈ F, ((canonicalCoefficients K hK β hR P).1.toReal : ℂ) := by
  let s : Finset (Finset (BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))) :=
    Finset.univ.filter (ExactSectorGoodCollection M)
  have hrestrict :
      ∑ C ∈ s, ∏ P ∈ C, exactSectorCoordinateCoefficient K hK β hR P =
      bipartitePatternPolynomial (exactSectorCoordinateCoefficient K hK β hR)
        (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) := by
    apply Finset.sum_subset
    · intro C hC
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hC).2.1⟩
    · intro C hC hnot
      have hn : ¬ ∀ P ∈ C, ExactSectorConnectedPattern P := by
        intro hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hC).2,hc⟩)
      push_neg at hn
      obtain ⟨P,hP,hdis⟩ := hn
      exact Finset.prod_eq_zero hP (by simp [exactSectorCoordinateCoefficient,hdis])
  rw [← hrestrict]
  apply Finset.sum_bij (fun C _ => C.image (fun P => exactSectorPatternTiles n Θ₁ Θ₂ P.1))
  · intro C hC
    exact exactSectorGoodCollection_image M C (Finset.mem_filter.mp hC).2
  · intro C hC D hD hCD
    exact Finset.image_injective (exactSectorPatternTiles_injective n Θ₁ Θ₂) hCD
  · intro F hF
    refine ⟨exactSectorCollectionPreimage M F hF,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,exactSectorCollectionPreimage_good M F hF⟩,
      exactSectorCollectionPreimage_image M F hF⟩
  · intro C hC
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro P hP
      exact if_pos ((Finset.mem_filter.mp hC).2.2 P hP)
    · intro P hP Q hQ he
      exact exactSectorPatternTiles_injective n Θ₁ Θ₂ he

/-- In the finite canonical regime, the coordinate polynomial is the
real value of the actual canonical completion. Finiteness is needed
only for the finite ENNReal sum, not for the algebraic reindexing. -/
theorem exactSectorCoordinatePolynomial_eq_completion_of_finite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hf : canonicalCompletion K hK β hR M ≠ ⊤) :
    bipartitePatternPolynomial (exactSectorCoordinateCoefficient K hK β hR)
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
        ((canonicalCompletion K hK β hR M).toReal : ℂ) := by
  rw [exactSectorCoordinatePolynomial_eq_sum]
  have hterm (F) (hF : F ∈ canonicalCompletionCollections M) :
      (∏ P ∈ F, (canonicalCoefficients K hK β hR P).1) ≠ ⊤ := by
    exact (lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ => bot_le) hF) (lt_top_iff_ne_top.mpr hf)).ne
  unfold canonicalCompletion
  rw [ENNReal.toReal_sum hterm]
  simp only [Complex.ofReal_sum, ENNReal.toReal_prod, Complex.ofReal_prod]

end
end TiltedIsing.Impl.RG
