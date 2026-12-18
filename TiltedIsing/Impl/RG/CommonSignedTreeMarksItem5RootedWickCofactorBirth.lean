-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedOrdinaryLines
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCofactorBirthSum

/-! # Residual-entry births on the rooted complete Wick label -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Sum all residual-entry births over the rooted child positions. The
new side supplies the ordinary line product. The difference supplies one
relative entry and no Gram factor. The surviving cofactor uses the two
ordinary Gram spaces, and every complete sine covariance is formed
before taking its norm. -/
theorem integral_centeredCofactorBirth_rooted_sum_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ)
    (hX : D.item5ShellControl j (X.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {r q n k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none))
    (hr : k + 1 = q - h.1.val.toList.length) :
    let e := finCongr hr
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let B (x : P) (i : Fin q) := (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
    let W (x : P) (i : Fin q) := (m i, (z x (Fin.castAdd n (Fin.natAdd q i))).2)
    let G (Z : Item5PrescribedExpansion D) (x : P) : Matrix (Fin q) (Fin q) ℂ := fun i u =>
      sineWickCovariance (Z.toPrimitive.paired j).value (α i) (β u) (B x i) (W x u)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let weight (x : P) := ∏ p, Real.exp (κ * conditionalRGScaledEdgeLength s (B x (bi p)).2 (W x (wi p)).2)
    let f i := item5CenteredLegCost (M * s) s (α i) (l i)
    let f' i := item5CenteredLegCost (M * s) s (β i) (m i)
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    let R := ((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k *
      ((∏ i, f (contractionResidualBlack h.2.val (e i))) *
        ∏ i, f' (contractionResidualWhite h.2.val (e i))))
    let C := ∏ p, ((‖1 + (Y.history j).2‖ * c₁) / s) * f (bi p) * f' (wi p)
    let row (x : P) :=
      (∑ b : Fin (k + 1), ∑ w : Fin (k + 1),
        ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
          item5WickMarkCovarianceFactor a h u (G X x) (G Y x) (.inr (.inr (e b, e w)))‖) * weight x
    Summable row ∧ (∑' x, row x) ≤ C * R := by
  intro e s P z B W G bi wi weight f f' ζ rel R C row
  let U (x : P) := ‖∏ p, G Y x (bi p) (wi p)‖ * weight x
  have hpaired : D.item5ShellControl j (Y.toPrimitive.paired j)
      (κ * Real.sqrt (Real.sqrt 2)) (‖1 + (Y.history j).2‖ * c₁)
      (‖1 + (Y.history j).2‖ * cΓ) M :=
    D.item5ShellControl_rescale j hY _ hζY
  have hU : Summable U ∧ (∑' x, U x) ≤ C :=
    item5_rootedOrdinaryLines_sum_le_of_shell j (Y.toPrimitive.paired j)
      hκ hpaired a h root pivot y α β l m haxes
  have hw (x : P) : 0 ≤ weight x := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hrow (x : P) : 0 ≤ row x :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (hw x)
  have hpoint (x : P) : row x ≤ U x * R := by
    have h :=
      X.integral_centeredCofactorBirth_sum_le_of_budget Y j hX hY hXY hζX hζY
        hM hΓ a h α β (B x) (W x) haxes hr
    refine (mul_le_mul_of_nonneg_right h (hw x)).trans_eq ?_
    exact mul_right_comm _ _ _
  have hs : Summable row := (hU.1.mul_right R).of_nonneg_of_le hrow hpoint
  refine ⟨hs, ?_⟩
  have hscl : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans (le_max_left _ _)
  have hrel : 0 ≤ rel := mul_nonneg
    (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)) (mul_nonneg hΓ hscl)
  have hcost (ax : Option (Fin 2)) (leg : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax
    · simpa only [item5CenteredLegCost, Option.elim_none, one_mul] using pow_nonneg hscl leg.2.order
    · exact mul_nonneg (mul_nonneg hM hscl) (pow_nonneg hscl _)
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg hrel (pow_nonneg (mul_nonneg (mul_nonneg hζ hΓ) hscl) _))
    (mul_nonneg (Finset.prod_nonneg fun _ _ => hcost _ _)
      (Finset.prod_nonneg fun _ _ => hcost _ _)))
  have hbound := hs.tsum_le_tsum hpoint (hU.1.mul_right R)
  rw [tsum_mul_right] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hU.2 hR)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
