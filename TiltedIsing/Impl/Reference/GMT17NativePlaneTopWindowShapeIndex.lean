-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeActivity
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowBoxContractions
import Mathlib.Tactic

/-! # The common finite degree and orientation index for bare contours -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- Slots for lengths below three in the higher sector are inactive. -/
def TopBoxContour.active {N : ℕ} : TopBoxContour N → Prop
  | .inl _ => True
  | .inr (_, _, k) => 3 ≤ k.val

theorem TopBoxContour.activity_eq_zero_of_inactive {N : ℕ} (v : ℝ)
    (t : TopBoxContour N) (h : ¬ t.active) : t.activity v = 0 := by
  cases t with
  | inl x => exact False.elim (h trivial)
  | inr x =>
    obtain ⟨b,x,k⟩ := x
    exact ite_eq_right h

/-- The positive bounded incoming degrees and orientations in the box.
The physical plaquette contributes one orientation. -/
abbrev TopBoxActiveShape (N : ℕ) :=
  {i : Fin (2 * N + 1) × Bool // 0 < i.1.val ∧ (i.1.val = 1 → i.2 = false)}

/-- Read the active shape and start from a boxed contour. -/
def TopBoxContour.activeShape {N : ℕ} (hN : 0 < N) (t : TopBoxContour N)
    (ht : t.active) : TopBoxActiveShape N × ↥(topReadoutBox N) :=
  match t with
  | .inl x => (⟨(⟨1, by omega⟩, false), by simp⟩, x)
  | .inr (b, x, k) =>
    have hk : 3 ≤ k.val := ht
    (⟨(⟨k.val - 1, by have := k.isLt; omega⟩, b), by
      constructor
      · change 0 < k.val - 1
        omega
      · intro h
        change k.val - 1 = 1 at h
        omega⟩, x)

/-- Construct the contour with a specified active shape and start. -/
def topBoxOfActiveShape {N : ℕ}
    (b : TopBoxActiveShape N) (x : ↥(topReadoutBox N)) : {t : TopBoxContour N // t.active} := by
  if h : b.val.1.val = 1 then
    exact ⟨.inl x, trivial⟩
  else
    have h3 : 3 ≤ b.val.1.val + 1 := by have := b.property.1; omega
    exact ⟨.inr (b.val.2, x, ⟨b.val.1.val + 1, by have := b.val.1.isLt; omega⟩), h3⟩

/-- The positive shape index has exactly the active finite contours,
with starts distinguished and with no orientation duplication. -/
noncomputable def topBoxContourActiveEquiv {N : ℕ} (hN : 0 < N) :
    {t : TopBoxContour N // t.active} ≃ TopBoxActiveShape N × ↥(topReadoutBox N) where
  toFun t := t.val.activeShape hN t.property
  invFun p := topBoxOfActiveShape p.1 p.2
  left_inv t := by
    apply Subtype.ext
    obtain ⟨t, ht⟩ := t
    cases t with
    | inl x => simp [TopBoxContour.activeShape, topBoxOfActiveShape]
    | inr t =>
      obtain ⟨b, x, k⟩ := t
      have hk : 3 ≤ k.val := ht
      have he : k.val - 1 + 1 = k.val := by omega
      have hn : k.val - 1 ≠ 1 := by omega
      simp [TopBoxContour.activeShape, topBoxOfActiveShape, hn, he]
  right_inv p := by
    obtain ⟨⟨⟨⟨d, hd⟩, b⟩, hpos, hb⟩, x⟩ := p
    change 0 < d at hpos
    rcases d with _ | _ | k
    · omega
    · have he : b = false := hb rfl
      subst b
      rfl
    · rfl

/-- The inverse preserves the degree used for the complete input word. -/
theorem topBoxOfActiveShape_degree {N : ℕ}
    (b : TopBoxActiveShape N) (x : ↥(topReadoutBox N)) :
    (topBoxOfActiveShape b x).val.degree = 2 * (b.val.1.val + 1) := by
  by_cases h : b.val.1.val = 1
  · simp [topBoxOfActiveShape, h, TopBoxContour.degree]
  · simp [topBoxOfActiveShape, h, TopBoxContour.degree]

/-- The half-valence index agrees with its active shape. -/
theorem topBoxOfActiveShape_pairDegree {N : ℕ}
    (b : TopBoxActiveShape N) (x : ↥(topReadoutBox N)) :
    (topBoxOfActiveShape b x).val.pairDegree = b.val.1.val := by
  by_cases h : b.val.1.val = 1 <;> simp [topBoxOfActiveShape, h, TopBoxContour.pairDegree]

/-- The boxed contour activity is the activity of its original
plane orientation. -/
theorem topBoxOfActiveShape_activity {N : ℕ} (v : ℝ)
    (b : TopBoxActiveShape N) (x : ↥(topReadoutBox N)) :
    (topBoxOfActiveShape b x).val.activity v = planeTopBareShapeActivity v b.val.1.val b.val.2 := by
  obtain ⟨⟨⟨d, hd⟩, b⟩, hp, hb⟩ := b
  change 0 < d at hp
  rcases d with _ | _ | k
  · omega
  · have he : b = false := hb rfl
    subst b
    rfl
  · simp [topBoxOfActiveShape, TopBoxContour.activity, planeTopBareShapeActivity]

/-- The boxed contour word agrees slotwise with the corresponding
original geometric shape placed at its boxed start. -/
theorem topBoxOfActiveShape_sites {N : ℕ}
    (b : TopBoxActiveShape N) (x : ↥(topReadoutBox N))
    (j : Fin (2 * (b.val.1.val + 1))) :
    (topBoxOfActiveShape b x).val.sites (j.cast (topBoxOfActiveShape_degree b x).symm) =
      x.val + planeTopBareShapeOffset b.val.1.val b.val.2 j := by
  obtain ⟨⟨⟨d, hd⟩, b⟩, hp, hb⟩ := b
  change 0 < d at hp
  rcases d with _ | _ | k
  · omega
  · rfl
  · rfl

end TiltedIsing.Impl.Reference.GMT17Native
