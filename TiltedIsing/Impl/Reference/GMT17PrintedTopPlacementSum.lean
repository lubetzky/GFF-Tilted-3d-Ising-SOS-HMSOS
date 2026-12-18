-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
public import TiltedIsing.Impl.Reference.GMT17PrintedTopCarrySum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSplit
import Mathlib.Tactic

/-! # The fast top contribution is a sum over relative contour placements -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The complete fast symbol at one relative placement in (6.58),
pp. 58–59. Both factorials and the signed connected Pfaffian remain
inside the placement sum for the whole tree. -/
noncomputable def topPlacementFastSymbol (a : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let degree := fun i => (endpoints i).degree
  let field := fun b : PlaneSlot degree =>
    bareFieldAt (Fin.cases 0 t b.1 + (endpoints b.1).sites b.2)
  ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
    (∏ i, (endpoints i).activity a) * ∑ e, topSelectionSymbol field e c k

private noncomputable def placedBareMonomial (a : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (i : Fin (s + 1)) :
    Σ d : ℕ, PlaneGroupedMonomial d :=
  ⟨(endpoints i).degree, ⟨(endpoints i).activity a, fun b =>
    bareFieldAt (Fin.cases 0 t i + (endpoints i).sites b)⟩⟩

private theorem top_words_eq_append (a w : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let t := topPlacementEquiv endpoints p
    ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p =
      (if s = 0 then (endpoints 0).words a 0 else []) ++
        contractFastWords 0 0 (placedBareMonomial a endpoints t) := by
  intro t
  let children : Fin (s + 1) → TreeWords := Fin.cases ((endpoints 0).words a 0)
    (fun i => (endpoints i.succ).words a (0 + (p.2 i).1))
  have hc : children = fun i => [placedBareMonomial a endpoints t i] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [children, Fin.cases_succ, zero_add, BareEndpoint.words, placedBareMonomial,
        t, topPlacementEquiv]
      rfl
  have h0 : children 0 = (endpoints 0).words a 0 := rfl
  change contractChildren 0 0 children = _
  rw [contractChildren, h0]
  congr 1
  rw [hc, contractFastChildren_singletons]

/-- At the first shell, (6.57)–(6.59), pp. 58–59, the fast part of
each whole tree is exactly its sum of tested signed contour
placements. The all-slow contribution is subtracted as a whole. -/
theorem TreeValue.top_fast_hasSum_placements {a w : ℝ} {d s : ℕ}
    {endpoints : Fin (s + 1) → BareEndpoint} {q : Probe 1 (2 * (d + 1))} {u : ℂ}
    (h : TreeValue a 0 (fun _ => (w, 0)) d ⟨s, endpoints⟩ q u) :
    HasSum (fun t : Fin s → Position => torusPairing q
      (topPlacementFastSymbol a endpoints t d q.color))
      (u - topCarryValue a d q ⟨s, endpoints⟩) := by
  let τ : GN 0 d := ⟨s, endpoints⟩
  let E := topPlacementEquiv endpoints
  let carry := torusPairing q
    ((if s = 0 then (endpoints 0).words a 0 else []).symbol d q.color)
  have hcarry : carry = topCarryValue a d q τ := by
    by_cases hs : s = 0 <;> simp [carry, topCarryValue, τ, hs, TreeWords.symbol, torusPairing]
  have hc : HasSum (fun _ : Fin s → Position => carry) carry := by
    by_cases hs : s = 0
    · subst s
      exact hasSum_single (fun i => Fin.elim0 i) fun _ hn => False.elim (hn (Subsingleton.elim _ _))
    · have hc0 : carry = 0 := by
        simp [carry, hs, TreeWords.symbol, torusPairing]
      simpa only [hc0] using (hasSum_zero : HasSum (fun _ : Fin s → Position => (0 : ℂ)) 0)
  have hTree : HasSum (fun p : ShellTree.Positions 0 ⟨s, endpoints⟩ =>
      torusPairing q ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p).symbol d q.color)) u :=
    h.2
  have hp := (E.symm.hasSum_iff.mpr hTree).sub hc
  rw [hcarry] at hp
  apply hp.congr_fun
  intro t
  symm
  rw [← hcarry]
  change torusPairing q
    ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 (E.symm t)).symbol d q.color) -
      carry = _
  rw [top_words_eq_append, torusPairing_symbol_append]
  change carry + _ - carry = _
  rw [add_sub_cancel_left]
  congr 1
  funext k
  rw [contractFastWords_symbol_top]
  change topPlacementFastSymbol a endpoints (E (E.symm t)) d q.color k = _
  rw [Equiv.apply_symm_apply]

/-- Read the complete fast successor in the two summation levels of
(6.57)–(6.59), pp. 58–59. The inner sum is the entire tested symbol
at each placement of the given tree. -/
theorem Step.top_fast_hasSum_nested {a w : ℝ} {U : Action 1}
    (h : Step a 0 (fun _ => (w, 0)) U)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    HasSum (fun τ : GN 0 d =>
      ∑' t : Fin τ.1 → Position, torusPairing q
        (topPlacementFastSymbol a τ.2 t d q.color))
      (U d q - torusPairing q (bareSymbol a d q.color)) := by
  obtain ⟨f, hf, hsum⟩ := h.top_fast_hasSum d q
  apply hsum.congr_fun
  rintro ⟨s, endpoints⟩
  exact (TreeValue.top_fast_hasSum_placements (hf ⟨s, endpoints⟩)).tsum_eq

/-- Each top selection can be anchored at its first retained field
on the conserving surface of (6.17), p. 49. The root change preserves
the entire connected Pfaffian in (6.59), p. 59. -/
theorem topPlacementFastSymbol_torus_eq_rooted (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)) :
    let degree := fun i => (endpoints i).degree
    let offset := fun b : PlaneSlot degree => (endpoints b.1).sites b.2
    let k := torusConservingMomenta c p
    topPlacementFastSymbol a endpoints t d c k =
      ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
        (∏ i, (endpoints i).activity a) *
          ∑ e, topSelectionSymbol
            (fun b => bareFieldAt (planeTopRelativePositions offset (e 0) t b)) e c k := by
  intro degree offset k
  unfold topPlacementFastSymbol
  dsimp only
  apply congrArg (fun x => ((s + 1).factorial : ℂ)⁻¹ *
    (((2 * (d + 1)).factorial : ℂ)⁻¹) * (∏ i, (endpoints i).activity a) * x)
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [topSelectionSymbol]
  split_ifs
  · rfl
  · rw [topConnectedPfaffian_eq_rooted offset t (e 0)]
    congr 1
    exact topExternalWord_eq_rooted offset t e c p

end TiltedIsing.Impl.Reference.GMT17Printed
