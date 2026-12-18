-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParent
public import TiltedIsing.Impl.Reference.GMT17NativeChartPacketFourier
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # Signed placement reassembly at a folded parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Root symbol using the inverse transport of the folded cell pairing.
The unary all-slow contribution is present exactly once. -/
noncomputable def foldedPreparedParentSymbol {s d : ℕ}
    (j : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
  let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
  let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
  (if s = 0 then (P 0).symbol d c k else 0) +
    ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
      (∏ i, (M t i).2.weight) *
        ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree t) =>
          StrictMono fun i => (planeSlots (degree t)).idxOf (e i)),
          parentSelectionSymbol (chartNativeFourierLine j z) (field t) e c k

/-- Increasing retained occurrences have multiplicity one against the
outgoing factorial. The insertion factorial counts the ordered children. -/
theorem foldedPreparedParentSymbol_eq_contractChildren {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    foldedPreparedParentSymbol j z P c k = (contractChildren j z P).symbol d c k := by
  classical
  have hline : chartNativeFourierLine j z = dressedLine j z :=
    chartNativeFourierLine_eq_of_norm_lt_one j hz
  simp only [foldedPreparedParentSymbol, hline, contractChildren, TreeWords.symbol,
    List.map_append, List.sum_append]
  congr 1
  · split_ifs <;> rfl
  · change _ = (contractFastChildren j z P).symbol d c k
    rw [contractFastChildren_symbol_ordered, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [parentSelectionSymbol_sum_increasing, sum_parentSelections_eq_ordered]
    have hf : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    rw [← mul_assoc ((2 * (d + 1)).factorial : ℂ)⁻¹, inv_mul_cancel₀ hf, one_mul]
    rw [mul_assoc]

/-- Evaluate the root of a printed placement in the folded pairing
on its prepared child forms at their joint relative translations. -/
noncomputable def ShellTree.foldedParentSymbol (a : ℝ) :
    (j : ℕ) → ShellHistory j → (τ : ShellTree j) → τ.Positions j →
    (d : ℕ) → (Fin (2 * (d + 1)) → Fin 4) → (Fin (2 * (d + 1)) → Momentum) → ℂ
  | 0, s, ⟨_r, children⟩, p, _, c, k =>
    foldedPreparedParentSymbol 0 (s 0).2
      (Fin.cases ((children 0).words a 0)
        (fun i => (children i.succ).words a (0 + (p.2 i).1))) c k
  | j + 1, s, .inl τ, p, _, c, k =>
    foldedPreparedParentSymbol (s := 0) (j + 1) (s (Fin.last _)).2
      (fun _ => (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap
        (prepareWord (s (Fin.last _)).2)) c k
  | j + 1, s, .inr ⟨r, children⟩, p, _, c, k =>
    let here := s (Fin.last _)
    let P := fun t : Unit ⊕ ShellTree j =>
      match t with
      | .inl _ => Unit
      | .inr τ => τ.Positions j
    let form (i : Fin (r + 2)) : Position → P (children i) → TreeWords :=
      match (motive := (t : Unit ⊕ ShellTree j) → Position → P t → TreeWords) children i with
      | .inl _ => fun x _ => localWord here.1 x
      | .inr τ => fun x u => (τ.words a j (s ∘ Fin.castSucc) x u).flatMap (prepareWord here.2)
    foldedPreparedParentSymbol (j + 1) here.2
      (Fin.cases (form 0 0 p.1) (fun i => form i.succ (0 + (p.2 i).1) (p.2 i).2)) c k

theorem ShellTree.foldedParentSymbol_eq_words (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (h : ‖((s (Fin.last j)).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (p : τ.Positions j) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    τ.foldedParentSymbol a j s p d c k = (τ.words a j s 0 p).symbol d c k := by
  cases j with
  | zero =>
    obtain ⟨r, children⟩ := τ
    exact foldedPreparedParentSymbol_eq_contractChildren 0 (s 0).2 h _ c k
  | succ j =>
    rcases τ with τ | ⟨r, children⟩
    · simpa only [ShellTree.foldedParentSymbol, ShellTree.words] using
        (foldedPreparedParentSymbol_eq_contractChildren (s := 0) (j + 1) _ h
          (fun _ => (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord (s (Fin.last _)).2))
          c k)
    · exact foldedPreparedParentSymbol_eq_contractChildren (j + 1) _ h _ c k

/-- Complete relative placements of a fixed printed shell tree sum to
the signed folded parent at every guarded depth. D4 supplies the
placement majorant for the full signed polynomial at that tree. -/
theorem ShellTree.hasSum_foldedParentSymbol (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (h : ‖((s (Fin.last j)).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    HasSum (fun p : τ.Positions j => torusPairing q ((τ.words a j s 0 p).symbol d q.color))
      (torusPairing q fun k => ∑' p : τ.Positions j, τ.foldedParentSymbol a j s p d q.color k) := by
  obtain ⟨B, _, hB⟩ := τ.symbolMass_placement_bound a j s hZ hD d
  simp_rw [τ.foldedParentSymbol_eq_words a j s h]
  exact τ.hasSum_torusPairing_of_placement_bound a j s 0 d q (hB 0)

end TiltedIsing.Impl.Reference.GMT17Printed
