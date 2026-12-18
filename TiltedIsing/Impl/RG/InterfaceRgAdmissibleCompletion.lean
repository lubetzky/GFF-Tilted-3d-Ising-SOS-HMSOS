-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleTorusCollections

/-! # Reindexing the RG completion by canonical matching patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section
local instance interfaceRgCompletionTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Encode the tile set of a canonical matching as RG edge orbits. -/
def interfaceRgMatchingEdges (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Finset (RGTorusEdgeOrbit T) :=
  hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL
    ⟨canonicalMatchingTiles M, fun p hp => (canonicalMatchingTiles_spec M p hp).1⟩

/-- Reading the encoded edge orbits recovers the canonical matching's tiles. -/
theorem interfaceRgMatchingEdges_image (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL M).image (hmsosRgTile T n Θ₁ Θ₂ hL) =
      canonicalMatchingTiles M := by
  exact interfaceRgTorusPattern_edges_roundtrip T n Θ₁ Θ₂ hL _

/-- Containment is preserved when the RG matching encodes the canonical matching. -/
theorem interfaceRgTorusPattern_containment_of_matching_image
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (R : Finset (RGTorusEdgeOrbit T))
    (hR : R.image (hmsosRgTile T n Θ₁ Θ₂ hL) = canonicalMatchingTiles M)
    (P : RGTorusPattern T) :
    P.1 ⊆ R ↔ hmsosRgPattern T n Θ₁ Θ₂ hL P.1 ⊆ canonicalMatchingTiles M := by
  rw [← hR]
  change P.1 ⊆ R ↔ P.1.image (hmsosRgTile T n Θ₁ Θ₂ hL) ⊆
    R.image (hmsosRgTile T n Θ₁ Θ₂ hL)
  constructor
  · exact Finset.image_subset_image
  · intro h e he
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    exact (hmsosRgTile_injective T n Θ₁ Θ₂ hL heq) ▸ hf

/-- The RG completion reindexes to the canonical completion when the two matching
representations have the same pattern-containment predicate. -/
theorem interfaceRgTorusCompletion_eq_canonical_of_containment
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (R : Finset (RGTorusEdgeOrbit T))
    (hcontain : ∀ P : RGTorusPattern T, P.1 ⊆ R ↔
      hmsosRgPattern T n Θ₁ Θ₂ hL P.1 ⊆ canonicalMatchingTiles M)
    (c : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ) :
    rgTorusPatternCompletion (fun P => c (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) R =
      ∑ F ∈ canonicalCompletionCollections M, ∏ P ∈ F, c P := by
  classical
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  let encode := fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1
  let families : Finset (Finset (RGTorusPattern T)) := Finset.univ.filter (IsAllowedRGFamily R)
  have himage : families.image (fun C => C.image encode) = canonicalCompletionCollections M := by
    ext F
    constructor
    · intro hF
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
      have hc := (Finset.mem_filter.mp hC).2
      apply interfaceRgTorusCollection_to_canonical T n Θ₁ Θ₂ hL M C
      · intro P hP
        exact (hcontain P).mp (hc P hP).1
      · intro P hP Q hQ hne
        exact (hc P hP).2 Q hQ hne
    · intro hF
      obtain ⟨C, hm, hd, he⟩ := interfaceRgTorusCollection_canonical_decode T n Θ₁ Θ₂ hL M F hF
      refine Finset.mem_image.mpr ⟨C, ?_, he⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro P hP
      exact ⟨(hcontain P).mpr (hm P hP), hd P hP⟩
  change (∑ C ∈ families, ∏ P ∈ C, c (encode P)) = _
  rw [← himage, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro C hC
    symm
    exact Finset.prod_image (fun P Q _ _ h =>
      interfaceRgTorusPattern_tiles_injective T n Θ₁ Θ₂ hL h)
  · intro C _ D _ h
    exact interfaceRgTorusCollection_encoding_injective T n Θ₁ Θ₂ hL h

/-- The corrected RG completion is positive on the RG representation of its reference
matching, uniformly in sectors at sufficiently large activity parameter. -/
theorem interfaceRgTorusCompletion_pos_of_matching_image
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (R : Finset (RGTorusEdgeOrbit T)),
      R.image (hmsosRgTile T n Θ₁ Θ₂ hL) = canonicalMatchingTiles
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend →
      0 < rgTorusPatternCompletion (interfaceRgTorusCoefficient U hn M β t T hL) R := by
  obtain ⟨t₀, ht₀⟩ := interfaceRgPeriodicCompletion_pos U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M T hL R hR
  change 0 < rgTorusPatternCompletion
    (fun P => interfaceRgPeriodicCoefficient U hn M β t
      (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) R
  rw [interfaceRgTorusCompletion_eq_canonical_of_containment T n Θ₁ Θ₂ hL
    (physicalFootprintReference (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M)).matching.descend R
    (interfaceRgTorusPattern_containment_of_matching_image T n Θ₁ Θ₂ hL _ R hR)]
  exact ht₀ t ht β hn M

/-- The completion is positive on the encoded reference matching. -/
theorem interfaceRgTorusCompletion_pos_reference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂),
      0 < rgTorusPatternCompletion (interfaceRgTorusCoefficient U hn M β t T hL)
        (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend) := by
  obtain ⟨t₀, ht₀⟩ := interfaceRgTorusCompletion_pos_of_matching_image U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M T hL
  apply ht₀ t ht β hn M T hL
  exact interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL _

/-- A completion depends only on coefficients of patterns contained in its matching. -/
theorem interfaceRgTorusCompletion_eq_of_coefficients {T : RGTorusShape}
    (R : Finset (RGTorusEdgeOrbit T)) (c d : RGTorusPattern T → ℝ)
    (h : ∀ P : RGTorusPattern T, P.1 ⊆ R → c P = d P) :
    rgTorusPatternCompletion c R = rgTorusPatternCompletion d R := by
  classical
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  unfold rgTorusPatternCompletion
  apply Finset.sum_congr rfl
  intro C hC
  apply Finset.prod_congr rfl
  intro P hP
  exact h P ((Finset.mem_filter.mp hC).2 P hP).1

/-- A coefficient family has positive completion at a reference matching if it agrees there
with that matching's corrected gas coefficients. -/
theorem interfaceRgTorusCompletion_pos_of_coefficients
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (c : RGTorusPattern T → ℝ),
      (∀ P : RGTorusPattern T,
        P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        c P = interfaceRgTorusCoefficient U hn M β t T hL P) →
      0 < rgTorusPatternCompletion c
        (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend) := by
  obtain ⟨t₀, ht₀⟩ := interfaceRgTorusCompletion_pos_reference U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M T hL c hc
  rw [interfaceRgTorusCompletion_eq_of_coefficients _ _ _ hc]
  exact ht₀ t ht β hn M T hL

end
end TiltedIsing.Impl.RG
