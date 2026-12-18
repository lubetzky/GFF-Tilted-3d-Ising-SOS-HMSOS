-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeTestControl
import Mathlib.Tactic

/-!
# Absolute endpoint evaluation on coupled polynomial tests

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An initial endpoint can be tested against a coupled
spatial expression of temperate growth. The relative-position sum is
absolutely convergent at every fixed endpoint anchor, including unpinned
anchors occurring inside a parent contraction. Summability over those
anchors requires the connecting shell lines and is a separate assertion.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A shifted lattice tuple is controlled by its relative-position length
and the fixed anchor. This keeps the anchor in the bound rather than
treating a translation-invariant kernel as summable over absolute tuples. -/
theorem renormalizedLatticeTuple_norm_le {k : ℕ}
    (x : RGAnchoredPositionTuple k) (a : ℤ × ℤ) :
    ‖(fun i => rgIntegerDisplacement (x.1 i + a))‖ ≤
      rgAnchoredTupleLength x + ‖rgIntegerDisplacement a‖ := by
  have hl : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hi : ‖rgIntegerDisplacement (x.1 i)‖ ≤ rgAnchoredTupleLength x := by
    apply (momentumProductNorm_le _).trans
    simpa only [rgAnchoredTupleLength, rgIntegerDisplacement] using
      Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
        momentumNorm_nonneg (rgIntegerDisplacement (x.1 j))) (Finset.mem_univ i)
  have heq : rgIntegerDisplacement (x.1 i + a) =
      rgIntegerDisplacement (x.1 i) + rgIntegerDisplacement a := by
    simp [rgIntegerDisplacement]
  rw [heq]
  linarith [norm_add_le (rgIntegerDisplacement (x.1 i)) (rgIntegerDisplacement a)]

/-- Every polynomially controlled coupled test can be evaluated against
the actual initial kernel at a fixed anchor, with absolute convergence. -/
theorem renormalizedInitialEndpoint_test_summable
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (G : RenormalizedTest (k + 1))
    (r : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ r) (a : ℤ × ℤ) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖V₀.coefficient (k + 1) α x.1 *
        G (fun i => rgIntegerDisplacement (x.1 i + a))‖) := by
  let A := ‖rgIntegerDisplacement a‖
  have hA : 0 ≤ A := norm_nonneg _
  have hm := (V₀.moment_summable k α r).mul_right (C * (1 + A) ^ r)
  apply hm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hL : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
  have hx := renormalizedLatticeTuple_norm_le x a
  have hp : (1 + ‖(fun i => rgIntegerDisplacement (x.1 i + a))‖) ^ r ≤
      (1 + rgAnchoredTupleLength x) ^ r * (1 + A) ^ r := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [A] at *
    nlinarith [mul_nonneg hL hA]
  rw [norm_mul]
  calc
    _ ≤ ‖V₀.coefficient (k + 1) α x.1‖ *
        (C * ((1 + rgAnchoredTupleLength x) ^ r * (1 + A) ^ r)) :=
      mul_le_mul_of_nonneg_left ((hG _).trans (mul_le_mul_of_nonneg_left hp hC))
        (norm_nonneg _)
    _ = _ := by ring

/-- Absolute convergence of the actual R₀ endpoint on every temperate
coupled test and at every anchor. The test's first derivative controls
its quadratic Taylor subtraction; no endpoint-amplitude estimate is
assumed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedInitialEndpoint_temperate_summable
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (F : RenormalizedTest (k + 1))
    (hF : Function.HasTemperateGrowth F) (a : ℤ × ℤ) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖V₀.coefficient (k + 1) α x.1 *
        renormalizedTestRemainder (k + 1) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖) := by
  obtain ⟨r, C, hC, hG⟩ := renormalizedTestRemainder_temperate_bound α F hF
  exact renormalizedInitialEndpoint_test_summable V₀ k α _ r hC hG a

end TiltedIsing.Impl.RG
