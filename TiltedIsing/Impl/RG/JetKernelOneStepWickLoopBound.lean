-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickPermutationBound
import Mathlib.Tactic

/-!
# The BBF majorant is unchanged by replacements on same-vertex lines

A split same-vertex Wick line has a bounded first factor and a summable
second factor. The absolute splitting-site sum can therefore replace
that line by a constant. Every BBF history marking crosses vertices,
so the replacement preserves the spatial majorant.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

private theorem history_eq_of_offVertex_eq {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (C D : Matrix (Fin q) (Fin q) ℂ)
    (hCD : ∀ i j, b i ≠ w j → D i j = C i j)
    (c : ContractionHistory q es.length) (hc : ContractionHistoryCompatible es b w c) :
    contractionCovarianceProduct D c = contractionCovarianceProduct C c := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    cases q with
    | zero => exact nomatch c
    | succ q =>
      rcases c with ⟨i, j, c⟩
      simp only [ContractionHistoryCompatible] at hc
      have hne : b i ≠ w j := by
        rcases Sym2.eq_iff.mp hc.1 with h | h
        · rw [h.1, h.2]
          exact ne_of_lt e.2
        · rw [h.1, h.2]
          exact ne_of_gt e.2
      simp only [contractionCovarianceProduct]
      rw [hCD i j hne]
      congr 1
      exact ih (b ∘ i.succAbove) (w ∘ j.succAbove) _ _
        (fun u v hv => hCD (i.succAbove u) (j.succAbove v) hv) c hc.2

/-- Changing all same-vertex entries leaves the positive spatial
BBF factor exactly unchanged, at a fixed Gram radius. -/
theorem jetKernelOneStepWickMajorant_eq_of_offVertex_eq
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C D : Matrix (Fin q) (Fin q) ℂ) (R : ℝ)
    (hCD : ∀ i j, a.blackVertex i ≠ a.whiteVertex j → D i j = C i j) :
    jetKernelOneStepWickMajorant a D R = jetKernelOneStepWickMajorant a C R := by
  unfold jetKernelOneStepWickMajorant
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro c hc
  have h := (Finset.mem_filter.mp hc).2
  rw [history_eq_of_offVertex_eq S.toList a.blackVertex a.whiteVertex C D hCD c h]

/-- A connected Wick matching with the same-vertex factors replaced
by any uniformly bounded numbers is still bounded by the BBF
majorant of the original covariance. -/
theorem jetKernelOneStep_wickPermutation_le_majorant_of_offVertex_eq
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C D : Matrix (Fin q) (Fin q) ℂ) (R : ℝ) (hR : 0 < R)
    (hD : ∀ i j, ‖D i j‖ ≤ R ^ 2)
    (hCD : ∀ i j, a.blackVertex i ≠ a.whiteVertex j → D i j = C i j)
    (σ : Equiv.Perm (Fin q)) :
    ‖if (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient D σ else 0‖ ≤ jetKernelOneStepWickMajorant a C R := by
  rw [← jetKernelOneStepWickMajorant_eq_of_offVertex_eq a C D R hCD]
  exact jetKernelOneStep_wickPermutation_le_majorant a heven D R hR hD σ

/-- A connected matching on more than one input vertex supplies an
actual outgoing or incoming line at any chosen marked vertex. Its
opposite occurrence belongs to an outside vertex, so the shell slice
on the marked occurrence can serve as the summable test. -/
theorem diracWickContractionGraph_exists_crossingAt
    {V : Type*} [Nontrivial V] {q : ℕ} (b w : Fin q → V) (σ : Equiv.Perm (Fin q))
    (h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤) (i : V) :
    ∃ j, (b (σ j) = i ∧ w j ≠ i) ∨ (w j = i ∧ b (σ j) ≠ i) := by
  obtain ⟨k, hk⟩ := exists_ne i
  have hreach : (diracWickContractionGraph b w σ).Reachable i k := by
    change (diracWickContractionGraph b w σ).reachableSetoid i k
    rw [h]
    trivial
  obtain ⟨l, hl, j, hj⟩ := hreach.nonempty_neighborSet_left hk.symm
  rcases hj with hp | hp
  · exact ⟨j, Or.inl ⟨hp.1, hp.2.trans_ne hl.symm⟩⟩
  · exact ⟨j, Or.inr ⟨hp.2, hp.1.trans_ne hl.symm⟩⟩

end TiltedIsing.Impl.RG
