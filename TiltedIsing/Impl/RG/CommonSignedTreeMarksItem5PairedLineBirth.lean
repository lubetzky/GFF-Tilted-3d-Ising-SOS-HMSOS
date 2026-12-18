-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SinePairingUnits
import Mathlib.Tactic

/-! # The marked line product in the recursive pairing units -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Integrate the paired line telescope over its independent parent
displacements. The selected slot pays the relative covariance and
incoming-ratio changes. All other slots pay their own ordinary controls. -/
theorem pairedProductLineBirth_sum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j k : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (l m : Fin k → JetLeg) (α β : Fin k → Option (Fin 2))
    (u v : Fin k → Pt) (rev : Fin k → Bool) (i : Fin k)
    (haxes : ∀ p, D.loc = .sine ∧ 0 < j ∨ α p = none ∧ β p = none) :
    let s := infraredScale D.shell j
    let left (p : Fin k) (x : Pt) := (l p, if rev p then u p else u p + x)
    let right (p : Fin k) (x : Pt) := (m p, if rev p then v p + x else v p)
    let line (Z : Item5PrescribedExpansion D) (p : Fin k) (x : Pt) :=
      sineWickCovariance (Z.toPrimitive.paired j).value (α p) (β p) (left p x) (right p x)
    let w (p : Fin k) (x : Pt) := jetKernelOneStepLineWeight κ s ((left p x).2 - (right p x).2)
    let C (p : Fin k) := c₁ / s *
      item5CenteredLegCost (M * s) s (α p) (l p) *
      item5CenteredLegCost (M * s) s (β p) (m p)
    let factor := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    let side (p : Fin k) :=
      if p < i then ‖1 + (Y.history j).2‖ else ‖1 + (X.history j).2‖
    let mark (x : Fin k → Pt) :=
      ‖item5ProductMark (fun p => line X p (x p)) (fun p => line Y p (x p)) i‖ *
        (∏ p, w p (x p))
    Summable mark ∧
      (∑' x, mark x) ≤ factor * (∏ p ∈ Finset.univ.erase i, side p) * ∏ p, C p := by
  classical
  intro s left right line w C factor side mark
  let cap (p : Fin k) := (if p = i then factor else side p) * C p
  have hOrd (Z : Item5PrescribedExpansion D) (hZ : D.item5ShellControl j (Z.oldPair j) κ c₁ cΓ M)
      (p : Fin k) :
      let f (x : Pt) := ‖line Z p x‖ * w p x
      Summable f ∧ (∑' x, f x) ≤ ‖1 + (Z.history j).2‖ * C p := by
    intro f
    let ζ : ℂ := 1 + (Z.history j).2
    let g x := ‖sineWickCovariance (Z.oldPair j).value (α p) (β p) (left p x) (right p x)‖ * w p x
    have h : Summable g ∧ (∑' x, g x) ≤ C p := by
      have hrow := centeredLine_rows_of_shell j (Z.oldPair j) hZ (l p) (m p) (α p) (β p)
        (u p) (v p) (haxes p)
      dsimp only at hrow
      by_cases hr : rev p = true
      · simpa only [g, left, right, w, hr, ite_true] using hrow.2
      · simpa only [g, left, right, w, ite_eq_right hr] using hrow.1
    have hf : f = fun x => ‖ζ‖ * g x := by
      funext x
      change ‖sineWickCovariance (rescalePairing (Z.oldPair j) ζ).value (α p) (β p)
        (left p x) (right p x)‖ * w p x = _
      rw [item5_sineWickCovariance_rescalePairing, norm_mul, mul_assoc]
    rw [hf, tsum_mul_left]
    exact ⟨h.1.mul_left _, mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩
  have hOther (p : Fin k) (hp : p ≠ i) :
      let f x := ‖(if p < i then line Y p x else line X p x)‖ * w p x
      Summable f ∧ (∑' x, f x) ≤ cap p := by
    by_cases h : p < i
    · simpa only [cap, side, ite_eq_right hp, ite_eq_left h] using hOrd Y hY p
    · simpa only [cap, side, ite_eq_right hp, ite_eq_right h] using hOrd X hX p
  have hChange :
      let f x := ‖line Y i x - line X i x‖ * w i x
      Summable f ∧ (∑' x, f x) ≤ 1 * cap i := by
    have hrow := X.pairedLine_difference_sum_le_of_shell Y j hX hXY (α i) (β i)
      (l i) (m i) (u i) (v i) (haxes i)
    dsimp only at hrow
    by_cases hr : rev i = true
    · simpa only [line, left, right, w, hr, ite_true, cap, factor, C, one_mul] using hrow.2
    · simpa only [line, left, right, w, ite_eq_right hr, cap, ite_true, factor, C, one_mul] using hrow.1
  have hsum := item5_productLineBirth_sum_le (line X) (line Y) w cap 1 i
    (fun _ _ => Real.exp_nonneg _) hOther hChange
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  simp only [one_mul, cap, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun p => if p = i then factor else side p) (Finset.mem_univ i),
    ite_eq_left rfl, mul_comm _ factor]
  congr 1
  exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_erase.mp hp).1

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
