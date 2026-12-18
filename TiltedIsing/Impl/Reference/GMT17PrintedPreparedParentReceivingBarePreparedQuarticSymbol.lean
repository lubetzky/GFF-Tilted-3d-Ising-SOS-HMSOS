-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import Mathlib.Tactic

/-! # The printed four-leg subtraction of a unary bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

private theorem barePrepared_quarticSymbol (D : InfraredShellData) (z : ℝ) (P : TreeWords)
    (γ : Fin 4 → Fin 4) (p : FreeMomenta 3) :
    let k := torusConservingMomenta γ p
    TreeWords.symbol (P.flatMap (prepareWord z)) 1 γ k =
      rescaleEven z 1 * (P.symbol 1 γ k - P.symbol 1 id 0 * localQuarticSymbol 1 γ k) := by
  classical
  intro k
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    have hM : (prepareWord z M).symbol 1 γ k = rescaleEven z 1 *
        (TreeWords.symbol [M] 1 γ k - TreeWords.symbol [M] 1 id 0 * localQuarticSymbol 1 γ k) := by
      by_cases h : M.1 = 1
      · rcases M with ⟨v, W⟩
        change v = 1 at h
        subst v
        rw [prepareWord_quartic_symbol_eq_sub_onsite D 1]
        simp [TreeWords.symbol, k]
        ring
      · have hR : (prepareWord z M).symbol 1 γ k = 0 := by
          unfold TreeWords.symbol
          apply List.sum_eq_zero
          intro c hc
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
          exact dite_eq_right (by rw [prepareWord_mem_degree hB]; exact h)
        rw [hR]
        simp [TreeWords.symbol, h]
    have hγ : TreeWords.symbol (M :: P) 1 γ k =
        TreeWords.symbol [M] 1 γ k + TreeWords.symbol P 1 γ k :=
      TreeWords.symbol_append_eq [M] P 1 γ k
    have h₄ : TreeWords.symbol (M :: P) 1 id 0 =
        TreeWords.symbol [M] 1 id 0 + TreeWords.symbol P 1 id 0 :=
      TreeWords.symbol_append_eq [M] P 1 id 0
    rw [List.flatMap_cons, TreeWords.symbol_append_eq, hM, ih, hγ, h₄]
    ring

private theorem bareUnary_top_quarticSymbol (a w : ℝ) (e : BareEndpoint)
    (he : 1 < e.degree) (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin 4 → Fin 4) (k : Fin 4 → Momentum) :
    (ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 p).symbol 1 γ k =
      topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1 γ k := by
  have hp : topPlacementEquiv (fun _ : Fin 1 => e) p = (fun i => Fin.elim0 i) :=
    funext fun i => Fin.elim0 i
  have h := top_words_eq_append a w (fun _ : Fin 1 => e) p
  change ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 p =
    (e.words a 0 ++ contractFastWords 0 0
      (placedBareMonomial a (fun _ : Fin 1 => e) (topPlacementEquiv (fun _ : Fin 1 => e) p))) at h
  rw [h, hp, TreeWords.symbol_append_eq]
  have hbare : (e.words a 0).symbol 1 γ k = 0 := by
    simp [BareEndpoint.words, TreeWords.symbol, ne_of_gt he]
  rw [hbare, zero_add, contractFastWords_symbol_top]
  rfl

/-- On the conserving surface the four-leg subtraction of a contracted
bare contour is its raw fast zero mode times the printed onsite
quartic symbol. The fields are rescaled once at shell one. -/
theorem printedPreparedBare_unaryPreparedQuartic_symbol (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (he : 1 < e.degree)
    (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (γ : Fin 4 → Fin 4) (p : FreeMomenta 3) :
    let P := ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s
    let k := torusConservingMomenta γ p
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1
    TreeWords.symbol (P.flatMap (prepareWord z)) 1 γ k =
      rescaleEven z 1 * (F γ k - F id 0 * localQuarticSymbol 1 γ k) := by
  intro P k F
  rw [barePrepared_quarticSymbol D z P γ p]
  change rescaleEven z 1 * (P.symbol 1 γ k - P.symbol 1 id 0 * localQuarticSymbol 1 γ k) = _
  rw [bareUnary_top_quarticSymbol a w e he s γ k, bareUnary_top_quarticSymbol a w e he s id 0]

/-- On an admissible shell-one packet, the signed printed subtraction
is the raw fast zero mode times the tested unit onsite quartic. -/
theorem printedPreparedBare_unaryPreparedQuartic_pairing (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (he : 1 < e.degree)
    (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 1 4) :
    let P := ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1
    torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      rescaleEven z 1 * (torusPairing q (F q.color) - F id 0 * localQuartic 1 1 1 q) := by
  intro P F
  let U := localQuarticSymbol 1 q.color
  let V (k : Fin 4 → Momentum) := F id 0 * U k
  have h : torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      torusPairing q (fun k => rescaleEven z 1 * (F q.color k - V k)) := by
    unfold torusPairing
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    change (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color
      (torusConservingMomenta q.color p)) * _ = _
    rw [printedPreparedBare_unaryPreparedQuartic_symbol D a w z e he s q.color p]
  rw [h, torusPairing_const_mul]
  apply congrArg (rescaleEven z 1 * ·)
  have hF : Continuous (F q.color) := continuous_topPlacementFastSymbol a _ _ 1 q.color
  have hV : Continuous V := by
    change Continuous (fun _ : Fin 4 → Momentum => F id 0 * U 0)
    exact continuous_const
  have hLocal : torusPairing q V = F id 0 * localQuartic 1 1 1 q :=
    torusPairing_const_mul q (F id 0) U
  rw [← hLocal]
  let k := torusConservingMomenta q.color
  let W (p : FreeMomenta 3) := ∏ i, (q.packet i).density (k p i)
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 3 : ℕ))⁻¹
  change c * (∫ p : FreeMomenta 3, (F q.color (k p) - V (k p)) * W p) =
    c * (∫ p : FreeMomenta 3, F q.color (k p) * W p) - c * (∫ p : FreeMomenta 3, V (k p) * W p)
  simp_rw [sub_mul]
  rw [integral_sub (integrable_torusTest_of_continuous q hF) (integrable_torusTest_of_continuous q hV),
    mul_sub]

end TiltedIsing.Impl.Reference.GMT17Printed
