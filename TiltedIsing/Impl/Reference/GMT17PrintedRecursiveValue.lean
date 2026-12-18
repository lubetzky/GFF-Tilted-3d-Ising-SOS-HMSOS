-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveTree
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
import Mathlib.Tactic

/-! # Identification of the whole-tree summand with GMT17 (6.58) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The degree-selected Fourier symbol of an anchored word, including its
ordered exterior sign in the determinant of (6.64)–(6.65), p. 61. -/
noncomputable def wordShapeSymbol (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (u : WordShape) : ℂ := by
  classical
  exact if h : u.1 = d then wordSymbol (h ▸ u.2) c k else 0

private theorem TreeWords.read_wordShapeSymbol (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    P.read (wordShapeSymbol d c k) = P.symbol d c k := by
  classical
  unfold TreeWords.read TreeWords.sumWords TreeWords.symbol
  congr 1
  apply List.map_congr_left
  intro M _
  by_cases h : M.1 = d <;> simp [wordShapeSymbol, wordShape, h]

private theorem TreeWords.sumWords_norm_wordShapeSymbol_le (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    P.sumWords (fun M => ‖M.2.weight * wordShapeSymbol d c k (wordShape M)‖) ≤
      P.symbolMass d := by
  classical
  induction P with
  | nil => rfl
  | cons M P ih =>
    unfold TreeWords.sumWords TreeWords.symbolMass at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add _ ih
    obtain ⟨e, M⟩ := M
    by_cases he : e = d
    · subst e
      simpa [wordShapeSymbol, wordShape, norm_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_wordSymbol_le M.field c k) (norm_nonneg M.weight)
    · simp [wordShapeSymbol, wordShape, he]

/-- Test an anchored word action on the admissible slow packets, with the
common translation imposed by (6.17), p. 49. -/
noncomputable def WordSeries.test (V : WordSeries) {j d : ℕ}
    (q : Probe j (2 * (d + 1))) : ℂ :=
  torusPairing q fun k => ∑' u, V u * wordShapeSymbol d q.color k u

/-- The tested recursive action of a shell tree in (6.58), p. 58. -/
noncomputable def ShellTree.recursiveAction (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) : Action (j + 1) :=
  fun _ q => (τ.recursiveWords a j s 0).test q

/-- At every guarded prefix the tested recursively evaluated action agrees
with the joint placement sum. Preparation and contraction have already
acted on the summed child actions before the final slow test. -/
theorem ShellTree.recursiveAction_eq_tsum (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ)
    (q : Probe (j + 1) (2 * (d + 1))) :
    τ.recursiveAction a j s d q =
      ∑' p : τ.Positions j, torusPairing q ((τ.words a j s 0 p).symbol d q.color) := by
  obtain ⟨C, _, hC⟩ := τ.symbolMass_placement_bound a j s hZ hD d
  have hs := τ.summable_symbolMass_of_placement_bound a j s 0 d (hC 0)
  rw [ShellTree.recursiveAction, τ.recursiveWords_eq_placedWordSeries a j s hZ hD 0]
  unfold WordSeries.test
  rw [(τ.hasSum_torusPairing_of_placement_bound a j s 0 d q (hC 0)).tsum_eq]
  congr 1
  funext k
  have h := hs.of_nonneg_of_le
    (g := fun p => (τ.words a j s 0 p).sumWords
      (fun M => ‖M.2.weight * wordShapeSymbol d q.color k (wordShape M)‖))
    (fun p => by rw [TreeWords.sumWords_eq_sum_get]; positivity)
    (fun p => (τ.words a j s 0 p).sumWords_norm_wordShapeSymbol_le d q.color k)
  rw [(hasSum_placedWordSeries_read_of_summable_norm (τ.words a j s 0) _ h).tsum_eq]
  exact tsum_congr fun p => (τ.words a j s 0 p).read_wordShapeSymbol d q.color k

namespace Functional

/-- The recursively evaluated tree of (6.58), p. 58, including the unary
all-slow quartic endpoint with weight one from (6.47), p. 53. -/
noncomputable def recursiveTreeValue (a : ℝ) :
    (j : ℕ) → ShellHistory j → (d : ℕ) → GN j d → Probe (j + 1) (2 * (d + 1)) → ℂ
  | 0, s, d, τ, q => τ.recursiveAction a 0 s d q
  | j + 1, s, _, .inl ⟨rfl⟩, q => trivialTreeValue (j + 1) (s (Fin.last _)).1 (s (Fin.last _)).2 q
  | j + 1, s, d, .inr τ, q => τ.recursiveAction a (j + 1) s d q

/-- Every summand of the Proposition 10 statement is the tested recursively evaluated
tree of (6.58), p. 58. Only the trajectory's two existing guards are used. -/
theorem recursiveTreeValue_eq_treeValue (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ)
    (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) :
    recursiveTreeValue a j s d τ q = treeValue a j s d τ q := by
  cases j with
  | zero => exact τ.recursiveAction_eq_tsum a 0 s hZ hD d q
  | succ j =>
    rcases τ with ht | τ
    · have he := ht.down
      subst d
      cases ht
      exact trivialTreeValue_eq_localQuartic _ _ _ _
    · exact τ.recursiveAction_eq_tsum a (j + 1) s hZ hD d q

/-- The finite placement truncations converge to the recursively computed
summand, including when the tree is the singleton all-slow carry. -/
theorem hasSum_placedTreeTest_recursiveTreeValue
    (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ)
    (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) :
    HasSum (fun p => placedTreeTest a j s d τ q p) (recursiveTreeValue a j s d τ q) := by
  rw [recursiveTreeValue_eq_treeValue a j s hZ hD d τ q, treeValue_eq_tsum_placedTreeTest]
  exact (treePlacement_summable_at a j s hZ hD d τ q).1.of_norm.hasSum

end Functional

end TiltedIsing.Impl.Reference.GMT17Printed
