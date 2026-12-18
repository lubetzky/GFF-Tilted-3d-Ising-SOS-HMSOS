-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneZeroBlocks
import Mathlib.Tactic

/-! # Retained subsets without contracted pairs

Step (b4-datum), pairs predicate. Among at least two incoming blocks, a
retained subset without contracted pairs has no spanning-tree history: the connected Wick graph on
`r + 1 ≥ 2` vertices has no edges. Hence its plane rows and its plane term vanish
(`NativePositionRetainedSubset.planeTerm_eq_zero_of_pairs_eq_zero`). Among a single block
(`r = 0`) the subset without pairs is the carried block and is not covered by this statement. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem contractionHistory_zero_false : ∀ {n : ℕ}, 1 ≤ n → ContractionHistory 0 n → False
  | 0, h, _ => absurd h (by omega)
  | _ + 1, _, h => (show Empty from h).elim

/-- With no contracted pairs and at least two vertices, there is no spanning-tree history. -/
theorem jetKernelOneStepWickHistories_isEmpty_of_pairs_zero {r : ℕ} (hr : 1 ≤ r)
    (b w : Fin 0 → Fin (r + 1)) : IsEmpty (JetKernelOneStepWickHistories b w) := by
  refine ⟨fun ⟨⟨S, hS⟩, h⟩ => ?_⟩
  have hcard : S.card = r := by
    have := wickSpanningTrees_card hS
    rw [Fintype.card_fin] at this
    omega
  exact contractionHistory_zero_false (by rw [Finset.length_toList, hcard]; exact hr) h.1

section

variable {r t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The summed plane history row vanishes if there are no contracted pairs and at least two
vertices. -/
theorem planeHistoryRowSum_eq_zero_of_pairs_zero {q : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ)
    (hq : q = 0) (hr : 1 ≤ r) :
    planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  subst hq
  have := jetKernelOneStepWickHistories_isEmpty_of_pairs_zero hr A.blackVertex A.whiteVertex
  unfold planeHistoryRowSum
  exact Finset.sum_of_isEmpty _

end

/-- The plane term of a retained subset without contracted pairs vanishes among at least two
blocks. -/
theorem NativePositionRetainedSubset.planeTerm_eq_zero_of_pairs_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (hK : K.pairs = 0) :
    planeTerm D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTerm
  split_ifs with hdeg
  · rw [planeHistoryRowSum_eq_zero_of_pairs_zero D g j K.occurrences K.pick root _ _ _ _ _ Ub
      factor hK hr, planeOutputTerm_zero]
    simp
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1
