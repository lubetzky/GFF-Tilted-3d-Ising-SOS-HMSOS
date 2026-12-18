-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineSum

import Mathlib.Tactic

/-! # The two ordinary controls for a fresh covariance line telescope -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem centeredLine_rows_of_shell {D : KernelChart} (j : ℕ)
    (g : JetKernelOneStepPairingData D.p) {κ c₁ cΓ M : ℝ}
    (hg : D.item5ShellControl j g κ c₁ cΓ M)
    (l m : JetLeg) (α β : Option (Fin 2)) (u v : Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let G := sineWickCovariance g.value α β
    let cap := c₁ / s * item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β m
    (Summable (fun x => ‖G (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ∧
      (∑' x, ‖G (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ≤ cap) ∧
    (Summable (fun x => ‖G (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ∧
      (∑' x, ‖G (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ≤ cap) := by
  intro s G cap
  have hbase : let f (x : Pt) := ‖G (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
      Summable f ∧ (∑' x, f x) ≤ cap := by
    have plain (S : JetKernelTreeShellControl g κ s c₁ cΓ)
        (ha : α = none) (hb : β = none) :
        Summable (fun x => ‖G (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) ∧
        (∑' x, ‖G (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) ≤ cap := by
      have hnone (L R : JetLeg × Pt) : G L R = g.value L R := by
        simp [G, ha, hb, sineWickCovariance, sineWickSite, sineWickWeight]
      have hc : cap = c₁ * s ^ (l.2.order + m.2.order) / s := by
        simp only [cap, ha, hb, item5CenteredLegCost, Option.elim_none, one_mul, pow_add]
        ring
      simpa only [hnone, hc] using ⟨S.line_summable l m, S.line_bound l m⟩
    cases hl : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hl] using hg
      obtain ⟨ha, hb⟩ := haxes.resolve_left (fun h => by simp [hl] at h)
      exact plain S ha hb
    | sine =>
      cases j with
      | zero =>
        obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := by
          simpa only [KernelChart.item5ShellControl, hl] using hg
        obtain ⟨ha, hb⟩ := haxes.resolve_left (fun h => Nat.not_lt_zero _ h.2)
        exact plain S ha hb
      | succ j =>
        obtain ⟨S⟩ : Nonempty (SineBranchShellControl g κ s c₁ cΓ M) := by
          simpa only [KernelChart.item5ShellControl, hl] using hg
        let f (x : Pt) := ‖G (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
        let F (x : Pt) := ‖G (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
          Real.le_sqrt_of_sq_le (by
            rw [one_pow]
            exact Real.le_sqrt_of_sq_le (by norm_num))
        have hκ : 0 ≤ κ := by
          exact nonneg_of_mul_nonneg_left S.shell.kappa_nonneg (by positivity)
        have hf (x : Pt) : f x ≤ F x := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hκ hroot) (Real.sqrt_nonneg _)
        have hs : Summable F := (S.lines l m α β).1
        have hf₀ (x : Pt) : 0 ≤ f x := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
        have hcost (a : Option (Fin 2)) (l : JetLeg) :
            item5CenteredLegCost S.radius s a l ≤ item5CenteredLegCost (M * s) s a l := by
          cases a with
          | none => exact le_rfl
          | some a => exact mul_le_mul_of_nonneg_right S.radius_le (pow_nonneg S.shell.scale_pos.le _)
        have hnonneg (a : Option (Fin 2)) (l : JetLeg) : 0 ≤ item5CenteredLegCost S.radius s a l := by
          cases a with
          | none => exact by simpa only [item5CenteredLegCost, Option.elim_none, one_mul] using
              (pow_nonneg S.shell.scale_pos.le l.2.order)
          | some a => exact mul_nonneg S.radius_nonneg (pow_nonneg S.shell.scale_pos.le _)
        have hcoef := div_nonneg S.shell.line_pos.le S.shell.scale_pos.le
        change Summable f ∧ (∑' x, f x) ≤ cap
        refine ⟨hs.of_nonneg_of_le hf₀ hf, ?_⟩
        exact ((hs.of_nonneg_of_le hf₀ hf).tsum_le_tsum hf hs).trans
          ((S.lines l m α β).2.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (hcost α l) hcoef) (hcost β m) (hnonneg β m)
            (mul_nonneg hcoef ((hnonneg α l).trans (hcost α l)))))
  exact jetKernelOneStep_pair_row_sum G
    (sineWickCovariance_translate g.value g.translate α β) κ s cap l m u v hbase.1 hbase.2

/-- Both endpoint shell controls and the relative line budget imply the
integrated signed tree-line estimate in the old units. The estimate uses
the actual centered orientation at each slot, including absent sine axes. -/
theorem Item5PrescribedExpansion.item5_productLineBirth_sum_le_of_shell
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
      sineWickCovariance (Z.oldPair j).value (α p) (β p) (left p x) (right p x)
    let w (p : Fin k) (x : Pt) := jetKernelOneStepLineWeight κ s ((left p x).2 - (right p x).2)
    let C (p : Fin k) := c₁ / s *
      item5CenteredLegCost (M * s) s (α p) (l p) *
      item5CenteredLegCost (M * s) s (β p) (m p)
    let mark (x : Fin k → Pt) :=
      ‖item5ProductMark (fun p => line X p (x p)) (fun p => line Y p (x p)) i‖ *
        (∏ p, w p (x p))
    Summable mark ∧ (∑' x, mark x) ≤ d * ∏ p, C p := by
  intro s left right line w C mark
  apply X.item5_productLineBirth_sum_le_of_budget Y j k hXY l m α β u v rev i (haxes i)
  intro p _
  have h (Z : Item5PrescribedExpansion D) (hZ : D.item5ShellControl j (Z.oldPair j) κ c₁ cΓ M) :
      let f (x : Pt) := ‖line Z p x‖ * w p x
      Summable f ∧ (∑' x, f x) ≤ C p := by
    have h := centeredLine_rows_of_shell j (Z.oldPair j) hZ (l p) (m p) (α p) (β p) (u p) (v p) (haxes p)
    dsimp only at h
    by_cases hr : rev p = true
    · simpa only [line, left, right, w, hr, ite_true] using h.2
    · simpa only [line, left, right, w, ite_eq_right hr] using h.1
  by_cases hp : p < i
  · simpa only [ite_eq_left hp] using h Y hY
  · simpa only [ite_eq_right hp] using h X hX

/-- Summing the fresh line mark over the actual tree slots costs one
factor of the tree size. A tree with no lines has an empty mark sum. -/
theorem Item5PrescribedExpansion.item5_treeLineBirth_sum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j k : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (l m : Fin k → JetLeg) (α β : Fin k → Option (Fin 2))
    (u v : Fin k → Pt) (rev : Fin k → Bool)
    (haxes : ∀ p, D.loc = .sine ∧ 0 < j ∨ α p = none ∧ β p = none) :
    let s := infraredScale D.shell j
    let left (p : Fin k) (x : Pt) := (l p, if rev p then u p else u p + x)
    let right (p : Fin k) (x : Pt) := (m p, if rev p then v p + x else v p)
    let line (Z : Item5PrescribedExpansion D) (p : Fin k) (x : Pt) :=
      sineWickCovariance (Z.oldPair j).value (α p) (β p) (left p x) (right p x)
    let w (p : Fin k) (x : Pt) := jetKernelOneStepLineWeight κ s ((left p x).2 - (right p x).2)
    let C (p : Fin k) := c₁ / s *
      item5CenteredLegCost (M * s) s (α p) (l p) *
      item5CenteredLegCost (M * s) s (β p) (m p)
    (∑ i, ∑' x : Fin k → Pt,
      ‖item5ProductMark (fun p => line X p (x p)) (fun p => line Y p (x p)) i‖ *
        (∏ p, w p (x p))) ≤ (k : ℝ) * (d * ∏ p, C p) := by
  intro s left right line w C
  calc
    _ ≤ ∑ _i : Fin k, d * ∏ p, C p := by
      apply Finset.sum_le_sum
      intro i _
      exact (X.item5_productLineBirth_sum_le_of_shell Y j k hX hY hXY l m α β u v rev i haxes).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The actual centered paired line separates the covariance change
and the incoming ratio change at the original endpoints. Its weighted
row is summable in both orientations, with one charge for each change. -/
theorem Item5PrescribedExpansion.pairedLine_difference_sum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (α β : Option (Fin 2)) (l m : JetLeg) (u v : Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let G (L R : JetLeg × Pt) :=
      sineWickCovariance (Y.toPrimitive.paired j).value α β L R -
        sineWickCovariance (X.toPrimitive.paired j).value α β L R
    let cap := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (c₁ / s *
      item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β m)
    (Summable (fun x => ‖G (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ∧
      (∑' x, ‖G (l, u + x) (m, v)‖ * jetKernelOneStepLineWeight κ s (u + x - v)) ≤ cap) ∧
    (Summable (fun x => ‖G (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ∧
      (∑' x, ‖G (l, u) (m, v + x)‖ * jetKernelOneStepLineWeight κ s (u - (v + x))) ≤ cap) := by
  intro s G cap
  let P (L R : JetLeg × Pt) := sineWickCovariance (X.oldPair j).value α β L R
  let Δ (L R : JetLeg × Pt) := sineWickCovariance (Y.oldPair j).value α β L R - P L R
  let a := ‖1 + (Y.history j).2‖
  let b := ‖(Y.history j).2 - (X.history j).2‖
  let C := c₁ / s * item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β m
  have hrow (L R : Pt → JetLeg × Pt) :
      let W x := jetKernelOneStepLineWeight κ s ((L x).2 - (R x).2)
      let f x := ‖Δ (L x) (R x)‖ * W x
      let g x := ‖P (L x) (R x)‖ * W x
      let h x := ‖G (L x) (R x)‖ * W x
      (Summable f ∧ (∑' x, f x) ≤ d * C) →
      (Summable g ∧ (∑' x, g x) ≤ C) →
      Summable h ∧ (∑' x, h x) ≤ cap := by
    intro W f g h hf hg
    have hle (x : Pt) : h x ≤ a * f x + b * g x := by
      have hp := norm_add_le ((1 + (Y.history j).2) * Δ (L x) (R x))
        (((Y.history j).2 - (X.history j).2) * P (L x) (R x))
      rw [norm_mul, norm_mul] at hp
      have he : G (L x) (R x) = (1 + (Y.history j).2) * Δ (L x) (R x) +
          ((Y.history j).2 - (X.history j).2) * P (L x) (R x) :=
        X.centeredPaired_sub Y j α β _ _
      calc
        h x ≤ (a * ‖Δ (L x) (R x)‖ + b * ‖P (L x) (R x)‖) * W x := by
          dsimp only [h, a, b]
          rw [he]
          exact mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
        _ = a * f x + b * g x := by simp only [f, g, add_mul, mul_assoc]
    have hsum := (hf.1.mul_left a).add (hg.1.mul_left b)
    have hs := hsum.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hle
    refine ⟨hs, (hs.tsum_le_tsum hle hsum).trans ?_⟩
    rw [Summable.tsum_add (hf.1.mul_left a) (hg.1.mul_left b), tsum_mul_left, tsum_mul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hf.2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hg.2 (norm_nonneg _))).trans_eq (by dsimp only [cap, a, b, C]; ring)
  have hrel := X.relativePairing_pinnedLine_of_budget Y j hXY α β haxes l m u v
  have hold := centeredLine_rows_of_shell j (X.oldPair j) hX l m α β u v haxes
  have hc : d * c₁ / infraredScale D.shell j *
      item5CenteredLegCost (M * infraredScale D.shell j) (infraredScale D.shell j) α l *
      item5CenteredLegCost (M * infraredScale D.shell j) (infraredScale D.shell j) β m = d * C := by
    change d * c₁ / s * item5CenteredLegCost (M * s) s α l *
      item5CenteredLegCost (M * s) s β m = d * C
    simp only [C, mul_div_assoc, mul_assoc]
  dsimp only at hrel
  rw [hc] at hrel
  exact ⟨hrow (fun x => (l, u + x)) (fun _ => (m, v)) hrel.1 hold.1,
    hrow (fun _ => (l, u)) (fun x => (m, v + x)) hrel.2 hold.2⟩

end TiltedIsing.Impl.RG.Packet3
