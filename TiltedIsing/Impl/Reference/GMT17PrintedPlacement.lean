-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Relative placements in the whole-tree sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The relative endpoint placements of a whole GN tree in (6.58),
p. 58, and (6.64), p. 61. The trivial quartic has one placement
after eliminating the common translation. -/
def GN.Placements : (j d : ℕ) → GN j d → Type
  | 0, _, tree => tree.Positions 0
  | j + 1, _, .inl _ => Unit
  | j + 1, _, .inr tree => tree.Positions (j + 1)

/-- The signed, tested contribution of one relative endpoint placement
in (6.58), p. 58, with the external fields of (6.65), p. 61. -/
noncomputable def placedTreeTest (a : ℝ) :
    (j : ℕ) → ShellHistory j → (d : ℕ) → (τ : GN j d) →
      Probe (j + 1) (2 * (d + 1)) → GN.Placements j d τ → ℂ
  | 0, s, d, tree, q, p =>
    torusPairing q ((tree.words a 0 s 0 p).symbol d q.color)
  | j + 1, s, _, .inl ⟨rfl⟩, q, _ =>
    localQuartic (j + 2) (s (Fin.last _)).1 1 q
  | j + 1, s, d, .inr tree, q, p =>
    torusPairing q ((tree.words a (j + 1) s 0 p).symbol d q.color)

/-- Each instance of the relational tree value asserts exactly the
guarded sum of the same placement contributions, including the singleton
placement of the trivial tree. -/
theorem treeValue_iff_hasSum_placedTreeTest {a j s d τ q t} :
    TreeValue a j s d τ q t ↔
      (∀ i : Fin (j + 1), dressingDefined i.val (s i).2) ∧
        HasSum (placedTreeTest a j s d τ q) t := by
  cases j with
  | zero =>
    obtain ⟨n, cs⟩ := τ
    rfl
  | succ j =>
    rcases τ with h | tree
    · have hd := h.down
      subst d
      cases h
      apply and_congr_right
      intro _
      change t = localQuartic (j + 2) (s (Fin.last _)).1 1 q ↔
        HasSum (fun _ : Unit => localQuartic (j + 2) (s (Fin.last _)).1 1 q) t
      have hu := hasSum_single () (fun i hi => False.elim (hi (Subsingleton.elim i ())))
        (f := fun _ : Unit => localQuartic (j + 2) (s (Fin.last _)).1 1 q)
      exact ⟨fun h => h.symm ▸ hu, fun h => h.unique hu⟩
    · rfl

/-- With the dressing guard in place, absolute placement summability
is equivalent to the existence of exactly one relational value. -/
theorem summable_placedTreeTest_norm_iff_existsUnique {a j s d τ q}
    (hd : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) :
    Summable (fun p => ‖placedTreeTest a j s d τ q p‖) ↔
      ∃! t, TreeValue a j s d τ q t := by
  constructor
  · intro hs
    have ht := treeValue_iff_hasSum_placedTreeTest.mpr ⟨hd, (Summable.of_norm hs).hasSum⟩
    exact ⟨_, ht, fun _ hu => hu.unique ht⟩
  · rintro ⟨_, ht, _⟩
    exact (treeValue_iff_hasSum_placedTreeTest.mp ht).2.summable.norm

end TiltedIsing.Impl.Reference.GMT17Printed
