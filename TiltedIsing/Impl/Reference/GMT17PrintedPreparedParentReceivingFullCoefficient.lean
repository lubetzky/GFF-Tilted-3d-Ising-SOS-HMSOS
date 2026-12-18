-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingIncomingCoefficient
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryBalance
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBalancedFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlateau
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import Mathlib.Tactic

/-! # Complete signed incoming coefficients at every prepared depth -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The original prepared child word series is zero on an unbalanced
incoming packet. The full signed coefficient has already summed each
physical placement at fixed charge and chart positions. -/
theorem printedPreparedInheritedFibre_eq_zero_of_fullCoefficient {j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (hc : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) (hq : ¬ InfraredBalancedLabels q.color) :
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
      torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ)) = 0 := by
  classical
  let K := printedPreparedSampledChildKernel D a j s w z (.inr τ)
  let φ := preparedParentCellProbe D q
  have hv (x : Fin (2 * (d + 1)) → Position) :
      K.value (2 * (d + 1)) (fun i => (q.color i, JetMultiIndex.zero)) x = 0 :=
    K.support _ _ (fun h => hq h.2.2) x
  have H := printedPreparedSampledChildKernel_ordered_lowTest_inherited_of_coefficient
    D a j s hZ hD w z τ (2 * d + 1) q.color φ
    (preparedParentCellProbe_summableFirst D (by omega) q)
    (fun x => by
      have h := hc d q.color x
      simp only [Sum.isLeft, Bool.false_eq_true, ite_false, one_mul] at h
      exact h)
  change (∑' x : Fin (2 * (d + 1)) → Position,
    K.value (2 * (d + 1)) (fun i => (q.color i, JetMultiIndex.zero)) x *
      ∏ i, φ.jetValue i (q.color i, JetMultiIndex.zero) (x i)) = _ at H
  simp only [hv, zero_mul, tsum_zero, φ, preparedParentCellPointTest_cellProbe, ite_true] at H
  have hF := printedPreparedInheritedPointSum_eq_printedFibre D a s hZ hD τ w z d q
  apply (mul_eq_zero_iff_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) :
    ((2 * (d + 1)).factorial : ℂ)⁻¹ ≠ 0)).mp
  change printedPreparedFibreFactor (2 * (d + 1)) * _ = 0
  exact hF.symm.trans ((congrArg (((2 * (d + 1)).factorial : ℂ)⁻¹ * ·) H.symm).trans (mul_zero _))

/-- The inherited unary successor has its full signed coefficient
on the sampler rows. The carry and the positive-fast-valence series
are balanced separately before the receiving subtraction. -/
theorem printedPreparedSampledUnary_fullCoefficient_of_child {j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1) (τ : ShellTree j)
    (hc : PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (.inr τ)) :
    PrintedPreparedSampledChildFullCoefficient D a (j + 1) s w z (.inr (.inl τ)) := by
  apply printedPreparedSampledInherited_fullCoefficient_of_rawBalance D a w z s hZ hD
  intro d q hq
  change (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
    torusPairing (preparedParentChargeProbe q γ)
      ((ShellTree.words a (j + 1) s (.inl τ) 0 p).symbol d γ)) = 0
  rw [preparedInheritedUnary_rawFibre_eq_add a s hZ hD τ d q,
    printedPreparedInheritedUnary_fast_eq_zero_of_unbalanced D a s hZ hD hz τ hc d le_rfl q hq,
    add_zero]
  exact printedPreparedInheritedFibre_eq_zero_of_fullCoefficient D a _ _ (s ∘ Fin.castSucc)
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) τ hc d q hq

/-- At each depth of a guarded prescribed history the complete signed
coefficient of every fresh or inherited child is the sampled coefficient.
The outgoing preparation uses independently prescribed quartic and ratio. -/
theorem printedPreparedSampledChild_fullCoefficient (D : InfraredShellData) (a : ℝ)
    (j : ℕ) (s : ShellHistory j) (hinit : s 0 = (bareCoordinate a, 0))
    (hguard : ∀ i, |(s i).2| ≤ 1 / 96) (w z : ℝ) (t : Unit ⊕ ShellTree j) :
    PrintedPreparedSampledChildFullCoefficient D a j s w z t := by
  induction j generalizing w z with
  | zero =>
    have hs : s = fun _ => (bareCoordinate a, 0) := by
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rwa [hi]
    rw [hs]
    exact printedPreparedSampledTopChild_fullCoefficient D a w z t
  | succ j ih =>
    have hnorm (i : Fin (j + 2)) : ‖((s i).2 : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hguard i).trans (by norm_num)
    have hZ (i : Fin (j + 2)) : 1 + (s i).2 ≠ 0 := by
      intro hz
      linarith [(abs_le.mp (hguard i)).1]
    have hD (i : Fin (j + 2)) : dressingDefined i.val (s i).2 := by
      by_cases hi : i.val = 0
      · have h0 : i = 0 := Fin.ext hi
        subst i
        simp [hinit, dressingDefined]
      · intro k _ hk
        have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val k : ℂ) = 0 := by exact_mod_cast hk
        have H := chartDressing_norm_lower (hnorm i) i.val k
        rw [hc, norm_zero] at H
        norm_num at H
    have hchildren (v : Unit ⊕ ShellTree j) :
        PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
          (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 v :=
      ih (s ∘ Fin.castSucc) hinit (fun i => hguard i.castSucc) _ _ v
    rcases t with ⟨⟩ | t
    · exact printedPreparedSampledFresh_value_eq_signed_points D a (j + 1) s w z hZ hD
    · rcases t with τ | ⟨r, trees⟩
      · exact printedPreparedSampledUnary_fullCoefficient_of_child D a w z s hZ hD
          ((hnorm (Fin.last (j + 1))).trans_lt (by norm_num)) τ (hchildren (.inr τ))
      · exact printedPreparedSampledBranch_fullCoefficient_of_guardedCoefficients
          D a w z s hguard trees (fun i => hchildren (trees i))

/-- The sampled inherited kernel has the signed printed value on every
incoming packet. For an unbalanced packet both original signed words
and the sampled form vanish. -/
theorem printedPreparedSampledInherited_lowForm_eq_printedFibre_of_fullCoefficient
    {j : ℕ} (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (hc : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ) := by
  classical
  by_cases hq : InfraredBalancedLabels q.color
  · exact printedPreparedSampledInherited_lowForm_eq_printedFibre_onIncomingProbe_of_balanced
      D a s hZ hD τ w z d q hq
  · rw [printedPreparedSampledChildKernel_lowForm_cellProbe_inherited D a j s hZ hD w z τ
      (2 * d) q, ite_eq_right hq,
      printedPreparedInheritedFibre_eq_zero_of_fullCoefficient D a w z s hZ hD τ hc d q hq, mul_zero]

/-- A signed prepared root fibre identifies the actual assembled child
on the entire closed incoming plateau. The spatially summable anchor
extends the packet identity to the low-form class used by contractions. -/
theorem printedPreparedInherited_lowEquivalent_of_signedFibre {j : ℕ} {I : Type}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (τ : ShellTree j) (hc : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (A : I → JetKernel chartCellFermi) {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    (hmass : (∑' i, (A i).normAt κ b t) < ⊤)
    (hSigned : ∀ (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))),
      HasSum (fun i => (A i).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ))) :
    (JetKernel.tsum A).LowEquivalent (chartCellSamplingRadius D (j + 1))
      (printedPreparedSampledChildKernel D a j s w z (.inr τ)) := by
  have hL := printedPreparedSampledChildKernel_finiteAt_zero D a j s hZ hD w z (.inr τ) b t
  apply printedPrepared_chartFibre_lowEquivalent_of_probeHasSum D (Nat.succ_pos j) A _
    hκ hb ht hmass hL
  intro d q
  rw [printedPreparedSampledInherited_lowForm_eq_printedFibre_of_fullCoefficient
    D a w z s hZ hD τ hc d q]
  exact hSigned d q

end TiltedIsing.Impl.Reference.GMT17Printed
