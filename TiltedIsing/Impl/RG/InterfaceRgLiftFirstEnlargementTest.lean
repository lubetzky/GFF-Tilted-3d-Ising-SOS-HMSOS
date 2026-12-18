-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityClosure
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness

/-! # Exact row-enlargement test in a common torus pattern (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]) -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set MeasureTheory TiltedIsing.Impl.Lozenge

/-- The complete ordered lift of the allowed tiles, including all translates of
a winding pattern. -/
def liftFirstEnlargementWindow {n a b : ℕ+} (P : Finset (PeriodicTile n a b)) :
    Set (HexVertex × HexVertex) :=
  {e | honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ projectPeriodicTile n a b e ∈ P}

/-- Positive-area projection of an open core closes within the torus pattern
exactly when the core lies in the covered region of the complete lifted
pattern. This is a window test even when the open core crosses a period seam. -/
theorem liftFirstEnlargement_subset_iff_core_subset {n a b : ℕ+}
    (φ : PeriodicFootprintReference n a b) (P : Finset (PeriodicTile n a b))
    (hP : (P : Set (PeriodicTile n a b)) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.spin)
    (A : Set DiagonalPoint) (hA : IsOpen A) :
    projectPeriodicTile n a b '' tilingClosure (surfacePlaquetteImage φ.spin) A ⊆ (P : Set (PeriodicTile n a b)) ↔
      A ⊆ coveredRegion (liftFirstEnlargementWindow P) := by
  let W := liftFirstEnlargementWindow P
  let T := surfacePlaquetteImage φ.spin
  have hT : IsPerfectHoneycombMatching T :=
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hWT : W ⊆ T := by
    rintro e ⟨he, hb, hp⟩
    exact periodicReference_surface_of_projected φ e he hb (hP hp)
  constructor
  · intro h x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (openCore_subset_coveredRegion T hT hA hx)
    exact Set.mem_iUnion₂.mpr ⟨e,
      ⟨hT.1 e he.1, (surfacePlaquetteImage_black_white _ he.1).1, h ⟨e, he, rfl⟩⟩, hxe⟩
  · rintro h _ ⟨e, he, rfl⟩
    by_contra hn
    have hw : e ∉ W := fun hw => hn hw.2.2
    have hnull (f : W) : volume (lozengeRegion e ∩ lozengeRegion f.val) = 0 :=
      perfectMatching_volume_inter_eq_zero T hT he.1 (hWT f.property)
        (fun heq => hw (heq.symm ▸ f.property))
    have hs : lozengeRegion e ∩ A ⊆ ⋃ f : W, lozengeRegion e ∩ lozengeRegion f.val := by
      intro x hx
      obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp (h hx.2)
      exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hx.1, hxf⟩
    have hz := measure_mono_null hs (measure_iUnion_null hnull)
    exact (ne_of_gt he.2) (by simp [diagonalArea, hz])

/-- An actual row tests its open union of balls against the common pattern.
On success both containing matchings give the same quotient tile closure. -/
theorem liftFirstRowEnlargement_test {n a b : ℕ+}
    (φ ψ : PeriodicFootprintReference n a b) (P : Finset (PeriodicTile n a b))
    (hφ : (P : Set (PeriodicTile n a b)) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.spin)
    (hψ : (P : Set (PeriodicTile n a b)) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage ψ.spin)
    (J : StraightRow) (R : ℝ) :
    (projectedTube n a b (surfacePlaquetteImage φ.spin) J R ⊆ (P : Set (PeriodicTile n a b)) ↔
      rowBallUnion J R ⊆ coveredRegion (liftFirstEnlargementWindow P)) ∧
    (projectedTube n a b (surfacePlaquetteImage ψ.spin) J R ⊆ (P : Set (PeriodicTile n a b)) ↔
      rowBallUnion J R ⊆ coveredRegion (liftFirstEnlargementWindow P)) ∧
    (rowBallUnion J R ⊆ coveredRegion (liftFirstEnlargementWindow P) →
      projectedTube n a b (surfacePlaquetteImage φ.spin) J R =
        projectedTube n a b (surfacePlaquetteImage ψ.spin) J R) := by
  have h₁ := liftFirstEnlargement_subset_iff_core_subset φ P hφ _
    (rowBallUnion_isOpen J R)
  have h₂ := liftFirstEnlargement_subset_iff_core_subset ψ P hψ _
    (rowBallUnion_isOpen J R)
  exact ⟨h₁, h₂, fun h => (projectedTube_eq_of_subset_commonPattern
    φ ψ P hφ hψ J R (h₁.mpr h)).symm⟩

/-- The complete stack-enlargement test in a common torus pattern reads
the remainder and the open cores of all retained rows. If it succeeds,
there is exact agreement of the enlarged patterns. -/
theorem liftFirstStackEnlargement_test {n a b : ℕ+} {ι : Type*} [Fintype ι]
    (φ ψ : PeriodicFootprintReference n a b) (P T : Finset (PeriodicTile n a b))
    (hφ : (P : Set (PeriodicTile n a b)) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.spin)
    (hψ : (P : Set (PeriodicTile n a b)) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage ψ.spin)
    (pieces : ι → StackCoverPiece) (L R : ℝ) :
    let test := (periodicRowRemainder n a b T pieces L : Set (PeriodicTile n a b)) ⊆ (P : Set (PeriodicTile n a b)) ∧
      ∀ j : ↥(retainedRows pieces L),
        rowBallUnion (retainedRow pieces L j) R ⊆ coveredRegion (liftFirstEnlargementWindow P)
    let E := fun ref : PeriodicFootprintReference n a b =>
      periodicStackEnlargement n a b (surfacePlaquetteImage ref.spin) T pieces L R
    ((E φ ⊆ (P : Set (PeriodicTile n a b))) ↔ test) ∧ ((E ψ ⊆ (P : Set (PeriodicTile n a b))) ↔ test) ∧
      (test → E φ = E ψ) := by
  intro test E
  have hrow (j : ↥(retainedRows pieces L)) :=
    liftFirstRowEnlargement_test φ ψ P hφ hψ (retainedRow pieces L j) R
  have reduce (ref : PeriodicFootprintReference n a b)
      (hr : ∀ j : ↥(retainedRows pieces L),
        (projectedTube n a b (surfacePlaquetteImage ref.spin) (retainedRow pieces L j) R
          ⊆ (P : Set (PeriodicTile n a b))) ↔
        (rowBallUnion (retainedRow pieces L j) R ⊆ coveredRegion (liftFirstEnlargementWindow P))) :
      (E ref ⊆ (P : Set (PeriodicTile n a b))) ↔ test := by
    change (_ ∪ (periodicRowRemainder n a b T pieces L : Set (PeriodicTile n a b)) ⊆ (P : Set (PeriodicTile n a b))) ↔ _
    rw [Set.union_subset_iff, Set.iUnion_subset_iff]
    exact ⟨fun h => ⟨h.2, fun j => (hr j).mp (h.1 j)⟩,
      fun h => ⟨fun j => (hr j).mpr (h.2 j), h.1⟩⟩
  refine ⟨reduce φ (fun j => (hrow j).1), reduce ψ (fun j => (hrow j).2.1), ?_⟩
  intro h
  dsimp only [E, periodicStackEnlargement]
  rw [show (⋃ j : ↥(retainedRows pieces L),
      projectedTube n a b (surfacePlaquetteImage φ.spin) (retainedRow pieces L j) R) =
      ⋃ j : ↥(retainedRows pieces L),
      projectedTube n a b (surfacePlaquetteImage ψ.spin) (retainedRow pieces L j) R
      from congrArg Set.iUnion (funext fun j => (hrow j).2.2 (h.2 j))]

end TiltedIsing.Impl.RG
