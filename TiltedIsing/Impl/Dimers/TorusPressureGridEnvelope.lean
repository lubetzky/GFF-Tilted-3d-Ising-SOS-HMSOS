-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureTaggedGrid
import Mathlib.Tactic

/-! # Reciprocal-symbol sums on grids separated from the liquid zeros

The constants below are derived from the proved simple-zero bounds. The
only grid premise is the c/m separation stipulated in the pressure limit.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Dimers

open RG

/-- Uniform reciprocal-symbol control on the actual separated tagged grid.
The strip width r remains free for the later quantitative limit. -/
theorem pressureTaggedGrid_reciprocalSymbolSum_le (w : LiquidHoneycombWeights) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (m : ℕ), 0 < m → ∀ τ₁ τ₂ : ℝ,
      τ₁ ∈ Set.Icc (0 : ℝ) 1 → τ₂ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ c r : ℝ, 0 < c → 0 < r →
      (∀ i < m, ∀ j < m, c / m ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootPlus w)) →
      (∀ i < m, ∀ j < m, c / m ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootMinus w)) →
      (∀ i < m, ∀ j < m, kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j) ≠ 0) ∧
      ((m : ℝ) ^ 2)⁻¹ *
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ‖(kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j))⁻¹‖) ≤
        A + 2 * B * ((2 * r / (2 * Real.pi / m) + 1) / c + 1 / r) := by
  obtain ⟨A, B, hA, hB, henv⟩ := kasteleynReciprocal_le_two_root_envelope w
  refine ⟨A, B, hA, hB, ?_⟩
  intro m hm τ₁ τ₂ hτ₁ hτ₂ c r hc hr hplus hminus
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpoint (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) := henv
    (pressureTaggedGrid m τ₁ τ₂ i j)
    (pressureTaggedGrid_mem_square m hm τ₁ τ₂ hτ₁ hτ₂ i j hi hj)
    ((div_pos hc hmR).trans_le (hplus i hi j hj))
    ((div_pos hc hmR).trans_le (hminus i hi j hj))
  refine ⟨fun i hi j hj => (hpoint i hi j hj).1, ?_⟩
  let dp := fun i j => (momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootPlus w))⁻¹
  let dm := fun i j => (momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootMinus w))⁻¹
  have hsum :
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        ‖(kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j))⁻¹‖) ≤
      (m : ℝ) ^ 2 * A + B *
        ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dp i j) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dm i j) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (A + B * (dp i j + dm i j)) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
          (hpoint i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).2))
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp_rw [Finset.sum_add_distrib]
        ring
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹)
  have he : ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) ^ 2 * A + B *
      ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dp i j) +
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dm i j)) =
      A + B * (((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dp i j) +
        ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dm i j)) := by
    field_simp
  rw [he] at hscaled
  apply hscaled.trans
  have hp := pressureTaggedGrid_reciprocalDistanceSum_le m hm τ₁ τ₂ (liquidRootPlus w) c r hc hr hplus
  have hn := pressureTaggedGrid_reciprocalDistanceSum_le m hm τ₁ τ₂ (liquidRootMinus w) c r hc hr hminus
  change ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dp i j) ≤ _ at hp
  change ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, dm i j) ≤ _ at hn
  nlinarith

end TiltedIsing.Impl.Dimers
