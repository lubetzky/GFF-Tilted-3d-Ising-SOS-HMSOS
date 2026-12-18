-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioQuadraticCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! # Oddness of the printed diagonal conserving germ -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory Filter Set
open scoped Topology

private def swapDiagonalProbe {j : ℕ} (q : Probe j 2) : Probe j 2 :=
  ⟨q.color, q.packet ∘ Equiv.swap 0 1⟩

private theorem diagonalTreeWords_symbol_neg (P : TreeWords) (c : Fin 4) (u : Momentum) :
    P.symbol 0 (fun _ => c) ![-(-u), -u] = -P.symbol 0 (fun _ => c) ![-u, u] := by
  unfold TreeWords.symbol
  rw [List.sum_neg, List.map_map]
  congr 1
  apply List.map_congr_left
  intro M _
  by_cases h : M.1 = 0
  · rcases M with ⟨d, M⟩
    change d = 0 at h
    subst d
    simp [wordSymbol, Matrix.det_fin_two]
    ring
  · simp [h]

private theorem diagonalTreeWords_swapPairing {j : ℕ} (q : Probe (j + 1) 2) (c : Fin 4)
    (hc : q.color = fun _ => c) (P : TreeWords) :
    torusPairing (swapDiagonalProbe q) (P.symbol 0 (fun _ => c)) =
      -torusPairing q (P.symbol 0 (fun _ => c)) := by
  rw [preparedParent_diagonal_torusPairing_eq_conservingPairing (swapDiagonalProbe q) c hc,
    preparedParent_diagonal_torusPairing_eq_conservingPairing q c hc]
  let f (p : FreeMomenta 1) :=
    P.symbol 0 (fun _ => c) (conservingMomenta p) * conservingWeight (swapDiagonalProbe q) p
  have hcomp : (∫ p : FreeMomenta 1, f (-p)) = ∫ p : FreeMomenta 1, f p :=
    (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg _) f
  have hneg (p : FreeMomenta 1) :
      f (-p) = -(P.symbol 0 (fun _ => c) (conservingMomenta p) * conservingWeight q p) := by
    have hw : conservingWeight (swapDiagonalProbe q) (-p) = conservingWeight q p := by
      simp [conservingWeight, swapDiagonalProbe, Fin.prod_univ_two, quadratic_conserving_tuple, mul_comm]
    simp only [f, hw, quadratic_conserving_tuple, Pi.neg_apply,
      diagonalTreeWords_symbol_neg, neg_mul]
  unfold conservingPairing
  change _ * (∫ p, f p) = _
  rw [← hcomp]
  simp_rw [hneg, integral_neg, mul_neg, Function.comp_apply]

private theorem printedDiagonal_swap_of_step {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    (q : Probe (j + 2) 2) (c : Fin 4) (hc : q.color = fun _ => c) :
    V 0 (swapDiagonalProbe q) = -V 0 q := by
  apply (hV.2 0 (swapDiagonalProbe q)).unique
  apply (hV.2 0 q).neg.congr_fun
  intro τ
  rcases τ with (h | τ)
  · exact (by decide : (0 : ℕ) ≠ 1) h.down |>.elim
  · unfold Functional.treeValue
    simp only [show (swapDiagonalProbe q).color = q.color from rfl, hc]
    simp_rw [diagonalTreeWords_swapPairing q c hc, tsum_neg]

/-- Every continuous conserving germ of a diagonal printed quadratic
successor is odd. The sign comes from exchanging the two determinant
columns on each placed tree, before taking the signed sum. -/
theorem printedDiagonal_germ_odd_of_step {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)}
    {V : Action (j + 2)} (hV : Functional.Step a (j + 1) s V)
    {c : Fin 4} {G : FreeMomenta 1 → ℂ}
    (hG : HasConservingGerm (V 0) (fun _ => c) G) :
    G =ᶠ[𝓝 0] fun p => -G (-p) := by
  apply hG.eventuallyEq
  obtain ⟨r, hr, hcont, htest⟩ := hG
  have hmaps : MapsTo (fun p : FreeMomenta 1 => -p) (Metric.ball 0 r) (Metric.ball 0 r) := by
    intro p hp
    simpa [Metric.mem_ball, dist_zero_right] using hp
  refine ⟨r, hr, (hcont.comp continuous_neg.continuousOn hmaps).neg, ?_⟩
  intro q hc hs
  have hts := htest (swapDiagonalProbe q) hc (fun i => hs (Equiv.swap 0 1 i))
  rw [printedDiagonal_swap_of_step hV q c hc] at hts
  let f (p : FreeMomenta 1) := G p * conservingWeight (swapDiagonalProbe q) p
  have hcomp : (∫ p : FreeMomenta 1, f (-p)) = ∫ p : FreeMomenta 1, f p :=
    (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg _) f
  have hneg (p : FreeMomenta 1) : f (-p) = G (-p) * conservingWeight q p := by
    have hw : conservingWeight (swapDiagonalProbe q) (-p) = conservingWeight q p := by
      simp [conservingWeight, swapDiagonalProbe, Fin.prod_univ_two, quadratic_conserving_tuple, mul_comm]
    exact congrArg (G (-p) * ·) hw
  unfold conservingPairing at hts ⊢
  change -V 0 q = _ * (∫ p, f p) at hts
  rw [← hcomp] at hts
  simp_rw [hneg] at hts
  simp_rw [neg_mul, integral_neg, mul_neg, ← hts, neg_neg]

end TiltedIsing.Impl.Reference.GMT17Printed
