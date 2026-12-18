-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
public import TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.Tactic

/-! # The one-endpoint top tree splits into carry and self-contractions -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem TreeWords.symbol_append (P Q : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (P ++ Q : TreeWords).symbol d c k = P.symbol d c k + Q.symbol d c k := by
  simp only [TreeWords.symbol, List.map_append, List.sum_append]

private theorem torusPairing_symbol_append {j d : ℕ} (q : Probe j (2 * (d + 1)))
    (P Q : TreeWords) :
    torusPairing q ((P ++ Q : TreeWords).symbol d q.color) =
      torusPairing q (P.symbol d q.color) + torusPairing q (Q.symbol d q.color) := by
  have hp := integrable_torusTest_of_continuous q (P.continuous_symbol d q.color)
  have hq := integrable_torusTest_of_continuous q (Q.continuous_symbol d q.color)
  simp only [torusPairing, TreeWords.symbol_append, add_mul]
  rw [integral_add hp hq, mul_add]

/-- The positive-degree test symbol of one phased bare endpoint in its
own degree is the determinant in (2.43)–(2.44), p. 18, and (6.5),
pp. 46–47. -/
theorem BareEndpoint.words_symbol (a : ℝ) (e : BareEndpoint)
    (color : Fin (2 * (e.degree + 1)) → Fin 4) (k : Fin (2 * (e.degree + 1)) → Momentum) :
    (e.words a 0).symbol e.degree color k =
      e.activity a * contourSymbol e.sites color k := by
  classical
  simp only [BareEndpoint.words, TreeWords.symbol, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, dite_eq_ite, ite_true, zero_add, add_zero]
  simp only [wordSymbol, contourSymbol, fieldSymbol_bareFieldAt]

/-- The bare endpoint contributes in its own external degree before
any fast legs are contracted. -/
theorem BareEndpoint.words_symbol_other_degree (a : ℝ) (e : BareEndpoint) {d : ℕ}
    (hd : d ≠ e.degree) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (e.words a 0).symbol d c k = 0 := by
  simp [BareEndpoint.words, TreeWords.symbol, Ne.symm hd]

private abbrev SinglePlacement := ChildPositions (fun _ : Fin 1 => Unit)

private def singlePlacement : SinglePlacement := ((), fun i => Fin.elim0 i)

private theorem singlePlacement_unique (p : SinglePlacement) : p = singlePlacement := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext i
    exact Fin.elim0 i

private theorem GN.bareEndpoint_words_at (a : ℝ) (s : ShellHistory 0) (d : ℕ)
    (e : BareEndpoint) (p : SinglePlacement) :
    ShellTree.words a 0 s (GN.bareEndpoint d e) 0 p =
      e.words a 0 ++ contractFastChildren 0 (s 0).2 (s := 0) (fun _ => e.words a 0) := by
  let P : Fin 1 → TreeWords := Fin.cases (e.words a 0)
    (fun i : Fin 0 => e.words a (0 + (p.2 i).1))
  have hc : P = fun _ => e.words a 0 := by
    funext i
    exact Fin.cases rfl (fun k => Fin.elim0 k) i
  calc
    _ = contractChildren 0 (s 0).2 P := rfl
    _ = _ := by rw [hc, contractChildren, ite_eq_left rfl]

/-- The whole one-endpoint tree at the top, (6.57)–(6.58), p. 58,
is the sum of the uncontracted bare contour and its signed fast
self-contractions. With just one endpoint the relative placement
index contains only the common origin convention. -/
theorem TreeValue.bareEndpoint_split {a : ℝ} {s : ShellHistory 0} {d : ℕ}
    {e : BareEndpoint} {q : Probe 1 (2 * (d + 1))} {t : ℂ}
    (h : TreeValue a 0 s d (GN.bareEndpoint d e) q t) :
    t = torusPairing q ((e.words a 0).symbol d q.color) +
      torusPairing q ((contractFastChildren 0 (s 0).2
        (s := 0) (fun _ => e.words a 0)).symbol d q.color) := by
  let f (p : SinglePlacement) :=
    torusPairing q ((ShellTree.words a 0 s (GN.bareEndpoint d e) 0 p).symbol d q.color)
  have ht : HasSum f t := h.2
  have hf : HasSum f (f singlePlacement) :=
    hasSum_single singlePlacement (fun p hne => False.elim (hne (singlePlacement_unique p)))
  rw [ht.unique hf]
  dsimp only [f]
  rw [GN.bareEndpoint_words_at, torusPairing_symbol_append]

end TiltedIsing.Impl.Reference.GMT17Printed
