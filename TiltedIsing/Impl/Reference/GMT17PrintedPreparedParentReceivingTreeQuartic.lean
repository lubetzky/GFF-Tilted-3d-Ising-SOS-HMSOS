-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # The signed quartic subtraction of a placed predecessor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter

private theorem preparedTreeWords_quarticSymbol (D : InfraredShellData) (z : ℝ) (P : TreeWords)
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

private theorem preparedTreeWords_quartic_pairing (D : InfraredShellData) (l : ℕ) (z : ℝ)
    (P : TreeWords) (q : Probe l 4) :
    torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      rescaleEven z 1 * (torusPairing q (P.symbol 1 q.color) -
        P.symbol 1 id 0 * localQuartic l 1 1 q) := by
  let F := P.symbol 1 q.color
  let U := localQuarticSymbol 1 q.color
  let V (k : Fin 4 → Momentum) := P.symbol 1 id 0 * U k
  have h : torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      torusPairing q (fun k => rescaleEven z 1 * (F k - V k)) := by
    unfold torusPairing
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    change (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color
      (torusConservingMomenta q.color p)) * _ = _
    rw [preparedTreeWords_quarticSymbol D z P q.color p]
  rw [h, torusPairing_const_mul]
  apply congrArg (rescaleEven z 1 * ·)
  have hF : Continuous F := P.continuous_symbol 1 q.color
  have hV : Continuous V := by
    change Continuous (fun _ : Fin 4 → Momentum => P.symbol 1 id 0 * U 0)
    exact continuous_const
  have hLocal : torusPairing q V = P.symbol 1 id 0 * localQuartic l 1 1 q :=
    torusPairing_const_mul q (P.symbol 1 id 0) U
  rw [← hLocal]
  let k := torusConservingMomenta q.color
  let W (p : FreeMomenta 3) := ∏ i, (q.packet i).density (k p i)
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 3 : ℕ))⁻¹
  change c * (∫ p : FreeMomenta 3, (F (k p) - V (k p)) * W p) =
    c * (∫ p : FreeMomenta 3, F (k p) * W p) - c * (∫ p : FreeMomenta 3, V (k p) * W p)
  simp_rw [sub_mul]
  rw [integral_sub (integrable_torusTest_of_continuous q hF) (integrable_torusTest_of_continuous q hV),
    mul_sub]

/-- The raw four-leg symbol of one printed tree, summed over its placements. -/
@[expose] noncomputable def printedPreparedTreeQuarticSymbol (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (τ : ShellTree j) (γ : Fin 4 → Fin 4) (k : Fin 4 → Momentum) : ℂ :=
  ∑' p : τ.Positions j, (τ.words a j s 0 p).symbol 1 γ k

private theorem treeQuarticPlacement_symbolMass (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2) :
    Summable (fun p : τ.Positions j => (τ.words a j s 0 p).symbolMass 1) := by
  let countPositions : Countable (τ.Positions j) := τ.countable_positions j
  obtain ⟨C, _, hM⟩ := τ.symbolMass_placement_bound a j s hZ hD 1
  exact τ.summable_symbolMass_of_placement_bound a j s 0 1 (hM 0)

/-- The four-leg placement symbol is continuous, and its zero mode in
the ordered charge packet is one quarter of the physical zero mode. -/
theorem printedPreparedTreeQuarticSymbol_germData (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2) :
    let F := printedPreparedTreeQuarticSymbol a j s τ
    (∀ γ, Continuous (F γ)) ∧ preparedParentChargeDensity id F 0 = F id 0 / 4 := by
  intro F
  refine ⟨fun γ => continuous_tsum (fun p => (τ.words a j s 0 p).continuous_symbol 1 γ)
    (treeQuarticPlacement_symbolMass a j s τ hZ hD)
    (fun p k => norm_treeWords_symbol_le (τ.words a j s 0 p) 1 γ k), ?_⟩
  apply chargeQuarticDensity_zero F
  · intro σ
    change (∑' p : τ.Positions j, (τ.words a j s 0 p).symbol 1 σ 0) =
      (Equiv.Perm.sign σ : ℂ) * ∑' p : τ.Positions j, (τ.words a j s 0 p).symbol 1 id 0
    rw [← tsum_mul_left]
    exact tsum_congr fun p => treeWords_quartic_zero_permute (τ.words a j s 0 p) σ
  · intro γ hγ
    change (∑' p : τ.Positions j, (τ.words a j s 0 p).symbol 1 γ 0) = 0
    exact (tsum_congr fun p => treeWords_quartic_zero_of_repeat (τ.words a j s 0 p) γ hγ).trans tsum_zero

/-- At any guarded predecessor, the four-leg placement sum subtracts
the signed raw zero mode times the printed onsite unit and applies
the prescribed receiving divisor once. Both sums use the D4 mass. -/
theorem printedPreparedTree_quarticPlacement_hasSum_onProbe {l : ℕ} (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (q : Probe l 4) :
    let P := τ.words a j s 0
    let F := printedPreparedTreeQuarticSymbol a j s τ
    HasSum (fun p : τ.Positions j => torusPairing q (TreeWords.symbol ((P p).flatMap (prepareWord z)) 1 q.color))
      (rescaleEven z 1 * (torusPairing q (F q.color) - F id 0 * localQuartic l 1 1 q)) := by
  intro P F
  let countPositions : Countable (τ.Positions j) := τ.countable_positions j
  have hbound : Summable (fun p : τ.Positions j => (P p).symbolMass 1) :=
    treeQuarticPlacement_symbolMass a j s τ hZ hD
  have hzero : Summable (fun p : τ.Positions j => (P p).symbol 1 id 0) :=
    (hbound.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      norm_treeWords_symbol_le (P p) 1 id 0).of_norm
  have htest := treeWords_hasSum_torusPairing_of_symbolMass P q hbound
  refine ((htest.sub (hzero.hasSum.mul_right (localQuartic l 1 1 q))).mul_left
    (rescaleEven z 1)).congr_fun fun p => ?_
  exact preparedTreeWords_quartic_pairing D l z (P p) q

/-- At any guarded predecessor, the four-leg placement sum subtracts
the signed raw zero mode times the printed onsite unit and applies
the prescribed receiving divisor once. Both sums use the D4 mass. -/
theorem printedPreparedTree_quarticPlacement_hasSum (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (q : Probe (j + 1) 4) :
    let P := τ.words a j s 0
    let F := printedPreparedTreeQuarticSymbol a j s τ
    HasSum (fun p : τ.Positions j => torusPairing q (TreeWords.symbol ((P p).flatMap (prepareWord z)) 1 q.color))
      (rescaleEven z 1 * (torusPairing q (F q.color) - F id 0 * localQuartic (j + 1) 1 1 q)) :=
  printedPreparedTree_quarticPlacement_hasSum_onProbe D a z j s τ hZ hD q

/-- The already transported raw fibre is the quartic placement symbol
tested on the same charge packets. -/
theorem printedPreparedTree_sampledQuarticFibre_eq (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (τ : ShellTree (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1) (q : Probe (j + 2) 4) :
    preparedParentSampledForestFibre D a j s 1 q (.inr τ) =
      ∑ γ : Fin 4 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTreeQuarticSymbol a (j + 1) s τ γ) := by
  unfold preparedParentSampledForestFibre
  refine Finset.sum_congr rfl fun γ _ => ?_
  let Q := preparedParentChargeProbe q γ
  have h := (τ.hasSum_sampledForestSymbol D a j 1 s hZ hD hz Q).tsum_eq
  change (∑' p : τ.Positions (j + 1), torusPairing Q (τ.sampledForestSymbol D a j s p 1 γ)) = _
  rw [show Q.color = γ from rfl] at h
  rw [h]
  apply congrArg (torusPairing Q)
  funext x
  exact tsum_congr fun p => τ.foldedParentSymbol_eq_words a (j + 1) s hz p 1 γ x

end TiltedIsing.Impl.Reference.GMT17Printed
