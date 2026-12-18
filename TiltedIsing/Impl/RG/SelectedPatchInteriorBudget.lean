-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropyNode
import Mathlib.Tactic

/-! # Fixed-width safety margin inside an entropy patch

See the proof of Lemma 5.4 [`lem:fat-coverage`]; the proof of Proposition 5.5 [`prop:fat_pattern`]. Vertices two cells from every
side of the entropy square have all three neighbors in the actual
boundary-deleted patch, for every plane matching.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- A vertex strictly inside the width-one boundary has its mate in
the square, regardless of the sampled orientation. -/
theorem selectedPatch_strictInterior_mem (L : ℕ) (T : Dimers.PlaneHoneycombMatching)
    (v : HexVertex) (hx : 1 ≤ v.1.1) (hx' : v.1.1 < (L : ℤ)-1)
    (hy : 1 ≤ v.1.2) (hy' : v.1.2 < (L : ℤ)-1) :
    v ∈ entropyInterior L T := by
  apply (mem_entropyInterior L T v).mpr
  constructor
  · rw [mem_entropySquare_iff]
    omega
  · change lozengeNeighbor v (T.val v) ∈ entropySquare L
    have h (i : Fin 3) : lozengeNeighbor v i ∈ entropySquare L := by
      rw [mem_entropySquare_iff]
      rcases v with ⟨⟨x,y⟩,c⟩
      dsimp at hx hx' hy hy'
      cases c <;> fin_cases i <;>
        simp [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord,
          blackVertex, whiteVertex] <;> omega
    exact h _

/-- Every vertex at least two cells from the boundary is genuinely
interior to the selected patch: all three neighbors survive deletion.
This derives the local interior condition from coordinates. -/
theorem selectedPatch_safeInterior_neighbors (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (v : HexVertex)
    (hx : 2 ≤ v.1.1) (hx' : v.1.1 < (L : ℤ)-2)
    (hy : 2 ≤ v.1.2) (hy' : v.1.2 < (L : ℤ)-2) :
    v ∈ entropyInterior L T ∧ ∀ i : Fin 3, lozengeNeighbor v i ∈ entropyInterior L T := by
  refine ⟨selectedPatch_strictInterior_mem L T v (by omega) (by omega) (by omega) (by omega), ?_⟩
  intro i
  apply selectedPatch_strictInterior_mem L T
  all_goals
    rcases v with ⟨⟨x,y⟩,c⟩
    dsimp at hx hx' hy hy'
    cases c <;> fin_cases i <;>
      simp [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord,
        blackVertex, whiteVertex] <;> omega

/-- The two-cell safety margin of the square, of a specified color. -/
@[expose] def selectedPatchSafeCore (L : ℕ) (c : Bool) : Finset HexVertex :=
  ((Finset.Ico (2 : ℤ) ((L : ℤ)-2)).product
    (Finset.Ico (2 : ℤ) ((L : ℤ)-2))).product ({c} : Finset Bool)

theorem selectedPatchSafeCore_subset (L : ℕ) (c : Bool) :
    selectedPatchSafeCore L c ⊆ (entropySquare L).filter (fun v => v.2 = c) := by
  intro v hv
  simp only [selectedPatchSafeCore, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_singleton] at hv
  apply Finset.mem_filter.mpr
  refine ⟨(mem_entropySquare_iff L v).mpr ?_,hv.2⟩
  rcases hv with ⟨⟨⟨h1,h2⟩,h3,h4⟩,_⟩
  omega

theorem selectedPatchSafeCore_card (L : ℕ) (c : Bool) :
    (selectedPatchSafeCore L c).card = (L-4)^2 := by
  have he : ((L : ℤ)-4).toNat = L-4 := Int.toNat_sub L 4
  simp [selectedPatchSafeCore, Finset.card_product, Int.card_Ico, pow_two,
    show (L : ℤ)-2-2 = (L : ℤ)-4 by ring, he]

/-- The full black or white square has exactly one vertex of the
specified color in each fundamental cell. -/
theorem selectedPatchSquare_color_card (L : ℕ) (c : Bool) :
    ((entropySquare L).filter (fun v => v.2 = c)).card = L^2 := by
  have he : (entropySquare L).filter (fun v => v.2 = c) =
      (entropyCells L).product ({c} : Finset Bool) := by
    ext v
    simp only [entropySquare, Finset.product_eq_sprod, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_singleton]
  rw [he]
  simp [entropyCells, Finset.card_product, Int.card_Ico, pow_two]

/-- At most `8L` vertices of each color fail the genuine interior
condition in any selected patch, including vertices deleted at the
boundary. This supplies the local `O(L)` loss in the proof of Lemma 5.4 [`lem:fat-coverage`]. -/
theorem selectedPatch_noninterior_card_le (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (c : Bool) :
    ((entropySquare L).filter (fun v => v.2 = c ∧
      ¬(v ∈ entropyInterior L T ∧ ∀ i : Fin 3, lozengeNeighbor v i ∈ entropyInterior L T))).card ≤
      8*L := by
  let Q := (entropySquare L).filter (fun v => v.2 = c)
  have hsub : (entropySquare L).filter (fun v => v.2 = c ∧
      ¬(v ∈ entropyInterior L T ∧ ∀ i : Fin 3, lozengeNeighbor v i ∈ entropyInterior L T)) ⊆
      Q \ selectedPatchSafeCore L c := by
    intro v hv
    obtain ⟨hvQ,hc,hn⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvQ,hc⟩,?_⟩
    intro hvcore
    simp only [selectedPatchSafeCore, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_singleton] at hvcore
    exact hn (selectedPatch_safeInterior_neighbors L T v
      hvcore.1.1.1 hvcore.1.1.2 hvcore.1.2.1 hvcore.1.2.2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (selectedPatchSafeCore_subset L c),
    selectedPatchSafeCore_card, selectedPatchSquare_color_card] at hcard
  have hle : L^2 - (L-4)^2 ≤ 8*L := by
    by_cases hL : 4 ≤ L
    · have hsub := Nat.sub_add_cancel hL
      have hsq : (L-4)^2 ≤ L^2 := Nat.pow_le_pow_left (Nat.sub_le L 4) 2
      have he := Nat.sub_add_cancel hsq
      nlinarith
    · have hL' : L ≤ 3 := by omega
      interval_cases L <;> norm_num
  exact hcard.trans hle

end TiltedIsing.Impl.RG
