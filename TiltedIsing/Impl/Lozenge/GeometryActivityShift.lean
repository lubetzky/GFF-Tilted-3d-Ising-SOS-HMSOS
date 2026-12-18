-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityEquivalence

/-!
# Diagonal translation of defect columns

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: the common lift ambiguity translates transverse
coordinates and column heights by the same integer. Dot and arrow
multiplicities, hence the excess, are unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pull back a spin configuration by the diagonal shift k(1,1,1). -/
def diagonalShiftSpin (k : ℤ) (σ : Cube → Bool) (c : Cube) : Bool :=
  σ (c + (k, k, k))

/-- Pull back the transverse support by the same common shift. -/
def diagonalShiftSupport (k : ℤ) (D : Finset Square) : Finset Square :=
  D.image (fun x => x - (k, k))

/-- Reference charge after the common diagonal shift (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def diagonalShiftHeight (k : ℤ) (h : Square → ℤ) (x : Square) : ℤ :=
  h (x + (k, k)) - k

@[simp] theorem mem_diagonalShiftSupport (k : ℤ) (D : Finset Square) (x : Square) :
    x ∈ diagonalShiftSupport k D ↔ x + (k, k) ∈ D := by
  simp only [diagonalShiftSupport, Finset.mem_image]
  exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
    fun h => ⟨x + (k, k), h, by abel⟩⟩

theorem diagonalShiftSpin_column (k : ℤ) (σ : Cube → Bool) (x : Square) :
    column (diagonalShiftSpin k σ) x = fun z => column σ (x + (k, k)) (z + k) := rfl

theorem diagonalShiftSpin_ends (k : ℤ) (σ : Cube → Bool) (hσ : HasVerticalEnds σ) :
    HasVerticalEnds (diagonalShiftSpin k σ) := by
  intro x
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hσ (x + (k, k))
  exact ⟨⟨L - k, fun z hz => hL (z + k) (by omega)⟩,
    ⟨R - k, fun z hz => hR (z + k) (by omega)⟩⟩

theorem diagonalShiftSpin_dots (k : ℤ) (σ : Cube → Bool) (x : Square) :
    dots (diagonalShiftSpin k σ) x = dots σ (x + (k, k)) := by
  unfold dots
  have he : dotLevels (diagonalShiftSpin k σ) x =
      (fun z : ℤ => z - k) '' dotLevels σ (x + (k, k)) := by
    ext z
    simp only [dotLevels, Set.mem_setOf_eq, Set.mem_image, diagonalShiftSpin_column]
    constructor
    · intro hz
      exact ⟨z + k, by simpa only [add_assoc, add_comm 1 k] using hz, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [sub_add_cancel, show w - k + 1 + k = w + 1 by omega] using hw
  rw [he]
  exact Set.ncard_image_of_injective _ (fun a b h => by omega)

theorem diagonalShiftSpin_arrows (k : ℤ) (σ : Cube → Bool) (x y : Square) :
    arrows (diagonalShiftSpin k σ) x y = arrows σ (x + (k, k)) (y + (k, k)) := by
  unfold arrows
  have he : arrowLevels (diagonalShiftSpin k σ) x y =
      (fun z : ℤ => z - k) '' arrowLevels σ (x + (k, k)) (y + (k, k)) := by
    ext z
    simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_image, diagonalShiftSpin_column]
    constructor
    · intro hz; exact ⟨z + k, hz, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [sub_add_cancel] using hw
  rw [he]
  exact Set.ncard_image_of_injective _ (fun a b h => by omega)

theorem squareNeighbors_translate (x t : Square) :
    squareNeighbors (x + t) = (squareNeighbors x).image (fun y => y + t) := by
  ext y
  simp only [squareNeighbors, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  congr 1 <;> simp [Prod.ext_iff] <;> omega

/-- The directed incident edge carrier commutes with translations. -/
theorem incidentDirectedEdges_shift (k : ℤ) (D : Finset Square) :
    incidentDirectedEdges (diagonalShiftSupport k D : Set Square) (by simp) =
      (incidentDirectedEdges (D : Set Square) (by simp)).image
        (fun e => (e.1 - (k, k), e.2 - (k, k))) := by
  simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset]
  unfold diagonalShiftSupport
  rw [Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro x hx
  simp only [directedEdgesAt, Finset.image_union, Finset.image_image]
  have hn := squareNeighbors_translate x (-(k, k))
  simp only [sub_eq_add_neg] at *
  rw [hn]
  simp only [Finset.image_image]
  rfl

/-- The unoriented incident edge carrier commutes with translations. -/
theorem incidentEdges_shift (k : ℤ) (D : Finset Square) :
    incidentEdges (diagonalShiftSupport k D : Set Square) (by simp) =
      (incidentEdges (D : Set Square) (by simp)).image
        (fun e => (e.1 - (k, k), e.2 - (k, k))) := by
  unfold incidentEdges
  rw [incidentDirectedEdges_shift, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro e he
  simp [squareLexLT]

/-- Exact excess invariance under a common diagonal shift (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem diagonalShiftSpin_excess (k : ℤ) (σ : Cube → Bool) (D : Finset Square) :
    preimageExcessOn (diagonalShiftSpin k σ) (diagonalShiftSupport k D) =
      preimageExcessOn σ D := by
  unfold preimageExcessOn
  congr 1
  · rw [diagonalShiftSupport, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      simp [diagonalShiftSpin_dots]
    · intro x hx y hy hxy
      exact sub_left_inj.mp hxy
  · congr 1
    rw [incidentEdges_shift, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro e he
      simp [arrMin, diagonalShiftSpin_arrows]
    · intro e he f hf hef
      exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst hef))
        (sub_left_inj.mp (congrArg Prod.snd hef))

end
end TiltedIsing.Impl.Lozenge
