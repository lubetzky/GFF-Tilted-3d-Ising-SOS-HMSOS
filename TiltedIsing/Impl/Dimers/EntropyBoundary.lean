-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyPatch
import Mathlib.Tactic

/-!
# The linear boundary budget of the entropy square

The carrier includes a strip of width one around all four sides. It contains all
inside endpoints of crossing edges, for every complete matching, as needed in the proof of Lemma 5.3 [`lem:entropy-patch`]. Constants here are absolute.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- Coordinates along the four sides of the entropy square. -/
@[expose] def entropySide (L : ℕ) (side : Fin 4) (i : Fin L) : HexCoord :=
  ![(0, (i : ℤ)), ((L : ℤ) - 1, (i : ℤ)),
    ((i : ℤ), 0), ((i : ℤ), (L : ℤ) - 1)] side

/-- A width-one boundary carrier; corners may have multiple codes. -/
@[expose] def entropyBoundary (L : ℕ) : Finset HexVertex :=
  Finset.univ.image fun z : Fin 4 × Fin L × Bool =>
    (entropySide L z.1 z.2.1, z.2.2)

theorem entropyBoundary_card_le (L : ℕ) : (entropyBoundary L).card ≤ 8 * L := by
  calc
    _ ≤ Fintype.card (Fin 4 × Fin L × Bool) := Finset.card_image_le
    _ = 8 * L := by simp [Fintype.card_prod]; omega

theorem mem_entropySquare_iff (L : ℕ) (v : HexVertex) :
    v ∈ entropySquare L ↔
      0 ≤ v.1.1 ∧ v.1.1 < L ∧ 0 ≤ v.1.2 ∧ v.1.2 < L := by
  simp [entropySquare, entropyCells, and_assoc]

/-- Every crossing is attached to the fixed-width boundary, without any hypothesis on its
orientation or on the Gibbs weights. -/
theorem entropyCrossing_boundary (L : ℕ) (T : PlaneHoneycombMatching)
    (v : HexVertex) (hv : v ∈ entropySquare L) (hout : T.mate v ∉ entropySquare L) :
    v ∈ entropyBoundary L := by
  classical
  have hv' := (mem_entropySquare_iff L v).mp hv
  have he : v.1.1 = 0 ∨ v.1.1 = (L : ℤ) - 1 ∨
      v.1.2 = 0 ∨ v.1.2 = (L : ℤ) - 1 := by
    by_contra h
    push_neg at h
    have hinner : ∀ i : Fin 3, lozengeNeighbor v i ∈ entropySquare L := by
      intro i
      rw [mem_entropySquare_iff]
      rcases v with ⟨⟨x,y⟩, c⟩
      dsimp at hv' h
      cases c <;> fin_cases i <;>
        simp [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord,
          blackVertex, whiteVertex] <;> omega
    exact hout (hinner (T.val v))
  have hx : v.1.1.toNat < L := by omega
  have hy : v.1.2.toNat < L := by omega
  rcases he with he | he | he | he
  · refine Finset.mem_image.mpr ⟨(0, ⟨v.1.2.toNat, hy⟩, v.2), Finset.mem_univ _, ?_⟩
    simp [entropySide, he, Prod.ext_iff, Int.toNat_of_nonneg hv'.2.2.1]
  · refine Finset.mem_image.mpr ⟨(1, ⟨v.1.2.toNat, hy⟩, v.2), Finset.mem_univ _, ?_⟩
    simp [entropySide, ← he, Prod.ext_iff, Int.toNat_of_nonneg hv'.2.2.1]
  · refine Finset.mem_image.mpr ⟨(2, ⟨v.1.1.toNat, hx⟩, v.2), Finset.mem_univ _, ?_⟩
    simp [entropySide, he, Prod.ext_iff, Int.toNat_of_nonneg hv'.1]
  · refine Finset.mem_image.mpr ⟨(3, ⟨v.1.1.toNat, hx⟩, v.2), Finset.mem_univ _, ?_⟩
    simp [entropySide, ← he, Prod.ext_iff, Int.toNat_of_nonneg hv'.1]

/-- All possible directed crossing edges lie in this finite, sample-independent carrier. -/
@[expose] def entropyPotentialCrossings (L : ℕ) : Finset (HexVertex × HexVertex) :=
  ((entropyBoundary L).product Finset.univ).image
    fun z : HexVertex × Fin 3 => (z.1, lozengeNeighbor z.1 z.2)

theorem entropyCrossings_subset (L : ℕ) (T : PlaneHoneycombMatching) :
    entropyCrossings L T ⊆ entropyPotentialCrossings L := by
  classical
  intro e he
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hv, hout⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_image.mpr ⟨(v, T.val v),
    Finset.mem_product.mpr ⟨entropyCrossing_boundary L T v hv hout, Finset.mem_univ _⟩, rfl⟩

theorem entropyPotentialCrossings_card_le (L : ℕ) :
    (entropyPotentialCrossings L).card ≤ 24 * L := by
  calc
    _ ≤ ((entropyBoundary L).product (Finset.univ : Finset (Fin 3))).card :=
      Finset.card_image_le
    _ = (entropyBoundary L).card * 3 := by simp
    _ ≤ 24 * L := by have := entropyBoundary_card_le L; omega

/-- A finite list of at most `exp(C L)` possible boundary data, uniformly in all samples
and weights (the proof of Lemma 5.3 [`lem:entropy-patch`]). It is harmless that the list includes unrealizable data. -/
theorem entropyCrossings_exponential_count :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      ∃ S : Finset (Finset (HexVertex × HexVertex)),
        (∀ T : PlaneHoneycombMatching, entropyCrossings L T ∈ S) ∧
        (S.card : ℝ) ≤ Real.exp (C * L) := by
  refine ⟨24 * Real.log 2, by positivity, fun L =>
    ⟨(entropyPotentialCrossings L).powerset,
      fun T => Finset.mem_powerset.mpr (entropyCrossings_subset L T), ?_⟩⟩
  rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ (entropyPotentialCrossings L).card ≤ 2 ^ (24 * L) :=
      pow_le_pow_right₀ (by norm_num) (entropyPotentialCrossings_card_le L)
    _ = Real.exp (24 * Real.log 2 * L) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
      congr 1
      push_cast
      simp only [Real.log_exp]
      ring

end TiltedIsing.Impl.Dimers

end
