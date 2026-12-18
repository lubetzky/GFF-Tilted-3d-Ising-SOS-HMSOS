-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeWords
public import TiltedIsing.External.Defs.GMT17PrintedShellHistory
public import TiltedIsing.External.Defs.GMT17PrintedChildPositions
public import TiltedIsing.External.Defs.GMT17PrintedShellTreePositions
public import TiltedIsing.External.Defs.GMT17PrintedPlacedChildren
public import TiltedIsing.External.Defs.GMT17PrintedShellTreeWords
public import TiltedIsing.External.Defs.GMT17PrintedFieldSymbol
public import TiltedIsing.External.Defs.GMT17PrintedWordSymbol
public import TiltedIsing.External.Defs.GMT17PrintedTreeWordsSymbol
import Mathlib.Tactic

/-! # Whole GN tree values on admissible slow fields

At each placement of the endpoints, (6.58) gives a finite signed word
polynomial. The common translation of the endpoints gives the periodic
conserving delta. After eliminating it we sum the tested, complete
polynomial over relative endpoint placements. Field differences and
symmetric gradients are evaluated in the determinant of external fields.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The unary slow quartic coefficient, with the (1/1!) factor and
empty fast Pfaffian of (6.58), pp. 58–59, included. The onsite
translation is integrated by the periodic delta of (6.17), p. 49. -/
noncomputable def trivialTreeValue (j : ℕ) (w z : ℝ) (q : Probe (j + 1) 4) : ℂ :=
  torusPairing q fun k =>
    let fields : Fin 4 → PlaneField := fun i => planeFieldAt (0, i)
    (w : ℂ) * selectedNodeFactor j z (fun _ : Fin 4 => (0 : Fin 1)) fields
      (Function.Embedding.refl _) * wordSymbol fields q.color k

private theorem fieldSymbol_at_origin (c : Fin 4) (k : Momentum) (i : Fin 4) :
    fieldSymbol c k (planeFieldAt (0, i)) = if i = c then 1 else 0 := by
  simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination, positionCharacter]

/-- In position space the trivial tree is the selected unary contraction
with all four fields slow. This is the exact carry from (6.47), (6.52),
pp. 53–54, at every anchor. -/
theorem trivialTree_wordTest (j : ℕ) (w z : ℝ) (q : Probe (j + 1) 4) (x : Position) :
    (w : ℂ) * selectedNodeCoefficient j z (fun _ : Fin 4 => (0 : Fin 1))
        (fun i => planeFieldAt (x, i)) (Function.Embedding.refl _) q =
      (w : ℂ) * wordTest q (fun i => planeFieldAt (x, i)) := by
  rw [selectedNodeCoefficient_unary_all_slow]

/-- After the common translation has been evaluated, the unary
all-slow contraction gives the normalized quartic of (6.47), p. 53. -/
theorem trivialTreeValue_eq_localQuartic (j : ℕ) (w z : ℝ) (q : Probe (j + 1) 4) :
    trivialTreeValue j w z q = localQuartic (j + 1) w 1 q := by
  unfold trivialTreeValue localQuartic
  congr 1
  funext k
  dsimp only
  rw [selectedNodeFactor_unary_all_slow, mul_one]
  simp only [wordSymbol, fieldSymbol_at_origin, localQuarticSymbol, eq_comm]

/-- The signed tree value of (6.57)–(6.59), pp. 58–59, with the
remainders and external fields of (6.64)–(6.65), p. 61. For shell
vertices, the placement sum tests the whole polynomial at once.
The common translation is imposed by (6.17), p. 49. The dressing
divisors of (6.43)–(6.45), pp. 52–53, must be defined on the active
shells of the prefix. -/
def TreeValue (a : ℝ) (j : ℕ) (s : ShellHistory j) (d : ℕ)
    (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) (t : ℂ) : Prop :=
  (∀ i : Fin (j + 1), dressingDefined i.val (s i).2) ∧
    match j, d, τ, q, s with
    | 0, d, .mk k cs, q, s =>
      let tree : ShellTree 0 := ⟨k, cs⟩
      HasSum (fun p : tree.Positions 0 =>
        torusPairing q ((tree.words a 0 s 0 p).symbol d q.color)) t
    | j + 1, d, .inr tree, q, s =>
      HasSum (fun p : tree.Positions (j + 1) =>
        torusPairing q ((tree.words a (j + 1) s 0 p).symbol d q.color)) t
    | j + 1, _, .inl ⟨rfl⟩, q, s =>
      t = localQuartic (j + 2) (s (Fin.last _)).1 1 q

theorem TreeValue.unique {a j s d τ q t u} (h : TreeValue a j s d τ q t)
    (hu : TreeValue a j s d τ q u) : t = u := by
  cases j with
  | zero =>
    obtain ⟨k, cs⟩ := τ
    exact h.2.unique hu.2
  | succ j =>
    rcases τ with ht | τ
    · have he := ht.down
      subst d
      cases ht
      exact h.2.trans hu.2.symm
    · exact h.2.unique hu.2

/-- The trivial tree contributes the all-slow local quartic in (6.57),
p. 58, with no extra normalization. -/
theorem TreeValue.trivial_eq {a j s q t}
    (h : TreeValue a (j + 1) s 1 (GN.trivial j) q t) :
    t = localQuartic (j + 2) (s (Fin.last _)).1 1 q :=
  h.2

/-- The compact trivial branch agrees with the signed unary selection
in (6.58), p. 58, before removing its unit contraction factor. -/
theorem TreeValue.trivial_eq_selected {a j s q t}
    (h : TreeValue a (j + 1) s 1 (GN.trivial j) q t) :
    t = trivialTreeValue (j + 1) (s (Fin.last _)).1 (s (Fin.last _)).2 q :=
  h.trivial_eq.trans (trivialTreeValue_eq_localQuartic _ _ _ _).symm

private theorem placedChildren_zeroWeights {s : ℕ} {P : Fin (s + 1) → Type}
    (j : ℕ) (z : ℝ) (x : Position) (p : ChildPositions P)
    (child : ∀ i, Position → P i → TreeWords) (h : (child 0 x p.1).ZeroWeights) :
    (placedChildren j z x p child).ZeroWeights :=
  contractChildren_zeroWeights j z _ h

/-- Every word of a whole tree has zero weight in the free flow. -/
theorem ShellTree.words_zeroWeights (j : ℕ) (τ : ShellTree j) (x : Position)
    (p : τ.Positions j) : (τ.words 0 j (fun _ => (0, 0)) x p).ZeroWeights := by
  induction j with
  | zero =>
    rcases τ with ⟨k, children⟩
    rw [ShellTree.words]
    apply placedChildren_zeroWeights
    exact (children 0).words_zeroWeights x
  | succ j ih =>
    rcases τ with τ | ⟨k, children⟩
    · rw [ShellTree.words]
      exact contractChildren_zeroWeights _ _ _ ((ih τ p).prepare 0)
    · rw [ShellTree.words]
      apply placedChildren_zeroWeights
      let P := fun c : Unit ⊕ ShellTree j =>
        match c with
        | .inl _ => Unit
        | .inr τ => τ.Positions j
      have h (c : Unit ⊕ ShellTree j) (u : P c) :
          ((match (motive := (e : Unit ⊕ ShellTree j) → Position → P e → TreeWords) c with
            | .inl _ => fun y _ => localWord 0 y
            | .inr τ => fun y v => (τ.words 0 j (fun _ => (0, 0)) y v).flatMap (prepareWord 0))
            x u).ZeroWeights := by
        cases c with
        | inl => exact localWord_zeroWeights x
        | inr τ => exact (ih τ u).prepare 0
      exact h (children 0) p.1

private theorem TreeWords.ZeroWeights.symbol_eq_zero {P : TreeWords} (h : P.ZeroWeights)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    P.symbol d c k = 0 := by
  induction P with
  | nil => rfl
  | cons M P ih =>
    have hM := h M List.mem_cons_self
    have ht : TreeWords.ZeroWeights P := fun N hN => h N (List.mem_cons_of_mem _ hN)
    simp only [TreeWords.symbol, List.map_cons, List.sum_cons, hM, zero_mul, dite_eq_ite,
      ite_self, zero_add]
    exact ih ht

private theorem dressingDefined_zero (j : ℕ) : dressingDefined j 0 := by
  intro p _
  simp

/-- Each whole physical tree of the free flow has value zero on every
slow test in (6.57), p. 58. -/
theorem TreeValue.zero (j d : ℕ) (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) :
    TreeValue 0 j (fun _ => (0, 0)) d τ q 0 := by
  refine ⟨fun i => dressingDefined_zero i.val, ?_⟩
  have h (k : ℕ) (τ : ShellTree k) (q : Probe (k + 1) (2 * (d + 1))) :
      HasSum (fun p : τ.Positions k =>
        torusPairing q ((τ.words 0 k (fun _ => (0, 0)) 0 p).symbol d q.color)) 0 := by
    have he : (fun p : τ.Positions k =>
        torusPairing q ((τ.words 0 k (fun _ => (0, 0)) 0 p).symbol d q.color)) = fun _ => 0 := by
      funext p
      simp [torusPairing, (τ.words_zeroWeights k 0 p).symbol_eq_zero]
    rw [he]
    exact hasSum_zero
  cases j with
  | zero =>
    rcases τ with ⟨k, children⟩
    exact h 0 ⟨k, children⟩ q
  | succ j =>
    rcases τ with hτ | τ
    · have he := hτ.down
      subst d
      cases hτ
      change 0 = localQuartic (j + 2) 0 1 q
      simp [localQuartic, localQuarticSymbol, torusPairing]
    · exact h (j + 1) τ q

end TiltedIsing.Impl.Reference.GMT17Printed
