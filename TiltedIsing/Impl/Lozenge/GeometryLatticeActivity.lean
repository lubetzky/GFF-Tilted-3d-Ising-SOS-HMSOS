-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedCoefficientLocality

/-!
# Lattice translation of defect columns

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the common lift ambiguity translates transverse
coordinates and column heights by the same integer. Dot and arrow
multiplicities, hence the excess, are unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pull back a spin configuration by an integral lattice displacement. -/
def latticeShiftSpin (v : Cube) (σ : Cube → Bool) (c : Cube) : Bool :=
  σ (c + v)

/-- Pull back the transverse support by the same common shift. -/
def latticeShiftSupport (v : Cube) (D : Finset Square) : Finset Square :=
  D.image (fun x => x - (v.1, v.2.1))

/-- Reference charge after the lattice translation (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def latticeShiftHeight (v : Cube) (h : Square → ℤ) (x : Square) : ℤ :=
  h (x + (v.1, v.2.1)) - v.2.2

@[simp] theorem mem_latticeShiftSupport (v : Cube) (D : Finset Square) (x : Square) :
    x ∈ latticeShiftSupport v D ↔ x + (v.1, v.2.1) ∈ D := by
  simp only [latticeShiftSupport, Finset.mem_image]
  exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
    fun h => ⟨x + (v.1, v.2.1), h, by abel⟩⟩

theorem latticeShiftSpin_column (v : Cube) (σ : Cube → Bool) (x : Square) :
    column (latticeShiftSpin v σ) x = fun z => column σ (x + (v.1, v.2.1)) (z + v.2.2) := rfl

theorem latticeShiftSpin_ends (v : Cube) (σ : Cube → Bool) (hσ : HasVerticalEnds σ) :
    HasVerticalEnds (latticeShiftSpin v σ) := by
  intro x
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hσ (x + (v.1, v.2.1))
  exact ⟨⟨L - v.2.2, fun z hz => hL (z + v.2.2) (by omega)⟩,
    ⟨R - v.2.2, fun z hz => hR (z + v.2.2) (by omega)⟩⟩

theorem latticeShiftSpin_dots (v : Cube) (σ : Cube → Bool) (x : Square) :
    dots (latticeShiftSpin v σ) x = dots σ (x + (v.1, v.2.1)) := by
  unfold dots
  have he : dotLevels (latticeShiftSpin v σ) x =
      (fun z : ℤ => z - v.2.2) '' dotLevels σ (x + (v.1, v.2.1)) := by
    ext z
    simp only [dotLevels, Set.mem_setOf_eq, Set.mem_image, latticeShiftSpin_column]
    constructor
    · intro hz
      exact ⟨z + v.2.2, by simpa only [add_assoc, add_comm 1 v.2.2] using hz, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [sub_add_cancel, show w - v.2.2 + 1 + v.2.2 = w + 1 by omega] using hw
  rw [he]
  exact Set.ncard_image_of_injective _ (fun a b h => by omega)

theorem latticeShiftSpin_arrows (v : Cube) (σ : Cube → Bool) (x y : Square) :
    arrows (latticeShiftSpin v σ) x y = arrows σ (x + (v.1, v.2.1)) (y + (v.1, v.2.1)) := by
  unfold arrows
  have he : arrowLevels (latticeShiftSpin v σ) x y =
      (fun z : ℤ => z - v.2.2) '' arrowLevels σ (x + (v.1, v.2.1)) (y + (v.1, v.2.1)) := by
    ext z
    simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_image, latticeShiftSpin_column]
    constructor
    · intro hz; exact ⟨z + v.2.2, hz, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [sub_add_cancel] using hw
  rw [he]
  exact Set.ncard_image_of_injective _ (fun a b h => by omega)

theorem squareNeighbors_latticeTranslate (x t : Square) :
    squareNeighbors (x + t) = (squareNeighbors x).image (fun y => y + t) := by
  ext y
  simp only [squareNeighbors, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  congr 1 <;> simp [Prod.ext_iff] <;> omega

/-- The directed incident edge carrier commutes with translations. -/
theorem incidentDirectedEdges_latticeShift (v : Cube) (D : Finset Square) :
    incidentDirectedEdges (latticeShiftSupport v D : Set Square) (by simp) =
      (incidentDirectedEdges (D : Set Square) (by simp)).image
        (fun e => (e.1 - (v.1, v.2.1), e.2 - (v.1, v.2.1))) := by
  simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset]
  unfold latticeShiftSupport
  rw [Finset.biUnion_image, Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro x hx
  simp only [directedEdgesAt, Finset.image_union, Finset.image_image]
  have hn := squareNeighbors_latticeTranslate x (-(v.1, v.2.1))
  simp only [sub_eq_add_neg] at *
  rw [hn]
  simp only [Finset.image_image]
  rfl

/-- The unoriented incident edge carrier commutes with translations. -/
theorem incidentEdges_latticeShift (v : Cube) (D : Finset Square) :
    incidentEdges (latticeShiftSupport v D : Set Square) (by simp) =
      (incidentEdges (D : Set Square) (by simp)).image
        (fun e => (e.1 - (v.1, v.2.1), e.2 - (v.1, v.2.1))) := by
  unfold incidentEdges
  rw [incidentDirectedEdges_latticeShift, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro e he
  simp [squareLexLT]

/-- Exact excess invariance under a lattice translation (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem latticeShiftSpin_excess (v : Cube) (σ : Cube → Bool) (D : Finset Square) :
    preimageExcessOn (latticeShiftSpin v σ) (latticeShiftSupport v D) =
      preimageExcessOn σ D := by
  unfold preimageExcessOn
  congr 1
  · rw [latticeShiftSupport, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      simp [latticeShiftSpin_dots]
    · intro x hx y hy hxy
      exact sub_left_inj.mp hxy
  · congr 1
    rw [incidentEdges_latticeShift, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro e he
      simp [arrMin, latticeShiftSpin_arrows]
    · intro e he f hf hef
      exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst hef))
        (sub_left_inj.mp (congrArg Prod.snd hef))

end
end TiltedIsing.Impl.Lozenge
