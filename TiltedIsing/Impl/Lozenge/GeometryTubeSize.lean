-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTube

/-!
# Total tile count of a straight tube

The proof of Proposition 3.6 [`prop:stack-witness`] uses a count of all tiles, in addition to the exceptional-orientation
count in the straight-tube lemma. The same midpoint window bounds all three orientations.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

/-- The full midpoint window has the expected rectangular cardinality bound. -/
theorem rowWindow_encard (J : StraightRow) (H : ℕ) :
    (rowWindow J H).encard ≤ ((J.length + 2 * H + 1) * (2 * H + 1) : ℕ) := by
  have h := midpointRectangle_encard J.orientation J.direction
    (rowTime J.orientation J.direction J.pathStart - H)
    (rowTime J.orientation J.direction J.pathStart + J.length + H)
    (rowLevel J.orientation J.direction J.pathStart - H)
    (rowLevel J.orientation J.direction J.pathStart + H)
  have hu : (rowTime J.orientation J.direction J.pathStart + J.length + H + 1 -
      (rowTime J.orientation J.direction J.pathStart - H)).toNat = J.length + 2 * H + 1 := by
    omega
  have hq : (rowLevel J.orientation J.direction J.pathStart + H + 1 -
      (rowLevel J.orientation J.direction J.pathStart - H)).toNat = 2 * H + 1 := by
    omega
  simpa only [rowWindow, hu, hq] using h

/-- A tile of a matching is determined by its incoming midpoint and orientation.
This uses uniqueness of the matched edge at its black vertex, including reversed edges. -/
theorem tileMidpointCode_injOn (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) :
    Set.InjOn (fun e : HexVertex × HexVertex =>
      (tileIncoming a d (tileBlackAnchor e) (edgeOrientation e.1 e.2), edgeOrientation e.1 e.2)) φ := by
  intro e he f hf h
  have ho := congrArg Prod.snd h
  have hp := congrArg Prod.fst h
  simp only at ho hp
  rw [ho] at hp
  have ha : tileBlackAnchor e = tileBlackAnchor f := by
    dsimp [tileIncoming] at hp
    split at hp
    · have hh := congrArg (fun p => p + midpointStep a d (edgeOrientation f.1 f.2)) hp
      simpa only [sub_add_cancel] using hh
    · exact hp
  have heinc : blackVertex (tileBlackAnchor e) = e.1 ∨
      blackVertex (tileBlackAnchor e) = e.2 := by
    rcases honeycomb_edge_canonical (hφ.1 e he) with h | h <;>
      rw [h] <;> simp [tileBlackAnchor, blackVertex, whiteVertex]
  have hfinc : blackVertex (tileBlackAnchor e) = f.1 ∨
      blackVertex (tileBlackAnchor e) = f.2 := by
    rw [ha]
    rcases honeycomb_edge_canonical (hφ.1 f hf) with h | h <;>
      rw [h] <;> simp [tileBlackAnchor, blackVertex, whiteVertex]
  obtain ⟨g, hg, hu⟩ := hφ.2 (blackVertex (tileBlackAnchor e))
  exact (hu e ⟨he, heinc⟩).trans (hu f ⟨hf, hfinc⟩).symm

/-- All tiles of the geometric tube inject into three copies of the enlarged midpoint window. -/
theorem straightTube_encard_window (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) {R : ℝ} (hR : 2 ≤ R) :
    (straightTube φ J R).encard ≤
      (3 * ((J.length + 2 * ⌈10 * R⌉₊ + 1) * (2 * ⌈10 * R⌉₊ + 1)) : ℕ) := by
  let code := fun e : HexVertex × HexVertex =>
    (tileIncoming J.orientation J.direction (tileBlackAnchor e) (edgeOrientation e.1 e.2),
      edgeOrientation e.1 e.2)
  have hmap : Set.MapsTo code (straightTube φ J R)
      (rowWindow J ⌈10 * R⌉₊ ×ˢ (Set.univ : Set (Fin 3))) := by
    intro e he
    have hcanon := honeycomb_edge_canonical (hφ.1 e he.1)
    have harea : 0 < diagonalArea (lozengeRegion (blackVertex (tileBlackAnchor e),
        whiteVertex (honeycombNeighborCoord (tileBlackAnchor e) (edgeOrientation e.1 e.2))) ∩
        rowBallUnion J R) := by
      have ha := he.2
      rcases hcanon with h | h
      · have hh := congrArg (fun f => diagonalArea (lozengeRegion f ∩ rowBallUnion J R)) h
        rwa [hh] at ha
      · have hh := congrArg (fun f => diagonalArea (lozengeRegion f ∩ rowBallUnion J R)) h
        rw [hh] at ha
        simpa only [lozengeRegion, Set.union_comm] using ha
    exact ⟨tube_midpoint_window J _ _ hR harea, Set.mem_univ _⟩
  have hi := Set.encard_le_encard_of_injOn hmap
    ((tileMidpointCode_injOn φ hφ J.orientation J.direction).mono (fun _ he => he.1))
  calc
    (straightTube φ J R).encard ≤
        (rowWindow J ⌈10 * R⌉₊ ×ˢ (Set.univ : Set (Fin 3))).encard := hi
    _ = (rowWindow J ⌈10 * R⌉₊).encard * 3 := by simp [Set.encard_prod]
    _ ≤ _ := by
      have hh := mul_le_mul_right (rowWindow_encard J ⌈10 * R⌉₊) (3 : ℕ∞)
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hh

/-- The total-tile estimate used in the proof of Proposition 3.6 [`prop:stack-witness`], with an absolute constant before
all geometric data. It also proves finiteness of the entire tube. -/
theorem straightTube_total_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ J : StraightRow,
      ∀ φ : Set (HexVertex × HexVertex), IsPerfectHoneycombMatching φ →
        ((straightTube φ J R).encard : ENNReal) ≤
          ENNReal.ofReal (C * (R * J.length + R ^ 2)) := by
  refine ⟨2048, by norm_num, ?_⟩
  intro R hR J φ hφ
  have hn := straightTube_encard_window φ hφ J hR
  have hc : (⌈10 * R⌉₊ : ℝ) < 10 * R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcw : 0 ≤ (⌈10 * R⌉₊ : ℝ) := by positivity
  have hlength : 0 ≤ (J.length : ℝ) := by positivity
  have hreal : (3 * ((J.length + 2 * ⌈10 * R⌉₊ + 1) * (2 * ⌈10 * R⌉₊ + 1)) : ℕ) ≤
      (2048 * (R * J.length + R ^ 2) : ℝ) := by
    push_cast
    have hw : 2 * (⌈10 * R⌉₊ : ℝ) + 1 ≤ 22 * R := by linarith
    have hprod := mul_le_mul_of_nonneg_left hw hlength
    have hsq : (2 * (⌈10 * R⌉₊ : ℝ) + 1) ^ 2 ≤ (22 * R) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hw
    nlinarith [mul_nonneg (by linarith : 0 ≤ R) hlength, sq_nonneg R]
  calc
    ((straightTube φ J R).encard : ENNReal) ≤
        ((3 * ((J.length + 2 * ⌈10 * R⌉₊ + 1) * (2 * ⌈10 * R⌉₊ + 1)) : ℕ) : ENNReal) := by
          exact_mod_cast hn
    _ = ENNReal.ofReal ((3 * ((J.length + 2 * ⌈10 * R⌉₊ + 1) *
        (2 * ⌈10 * R⌉₊ + 1)) : ℕ) : ℝ) := by simp only [ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end TiltedIsing.Impl.Lozenge
