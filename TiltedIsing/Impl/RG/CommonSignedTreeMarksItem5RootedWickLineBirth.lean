-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedLineBirthSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLineBirthMass

/-! # Sum the integrated line births on a rooted complete Wick history -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The original marked Wick factor has a summable rooted line-birth
mass. Its residual determinant uses the ordinary old-side Gram bound.
The selected line pays the relative covariance and incoming-ratio changes,
and each complete sine covariance is formed before its absolute value. -/
theorem integral_centeredLineBirth_rooted_sum_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let k := h.1.val.toList.length
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let B (x : P) (i : Fin q) := (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
    let W (x : P) (i : Fin q) := (m i, (z x (Fin.castAdd n (Fin.natAdd q i))).2)
    let G (Z : Item5PrescribedExpansion D) (x : P) : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance (Z.toPrimitive.paired j).value (α i) (β k) (B x i) (W x k)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let weight (x : P) (p : Fin k) := jetKernelOneStepLineWeight κ s ((B x (bi p)).2 - (W x (wi p)).2)
    let f i := item5CenteredLegCost (M * s) s (α i) (l i)
    let f' i := item5CenteredLegCost (M * s) s (β i) (m i)
    let R := ((‖1 + (X.history j).2‖ * cΓ) * s) ^ (q - k) *
      ((∏ i, f (contractionResidualBlack h.2.val i)) * ∏ i, f' (contractionResidualWhite h.2.val i))
    let C := ∏ p, c₁ / s * f (bi p) * f' (wi p)
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let factor := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    let row (i : Fin k) (x : P) :=
      ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u (G X x) (G Y x) (.inr (.inl i))‖ *
        ∏ p, weight x p
    (∀ i, Summable (row i)) ∧ (∑ i, ∑' x, row i x) ≤ (k : ℝ) * (factor * ζ ^ (k - 1) * C) * R := by
  intro k s P z B W G bi wi weight f f' R C ζ factor row
  let paired := X.toPrimitive.paired j
  have hpaired : D.item5ShellControl j paired κ (‖1 + (X.history j).2‖ * c₁)
      (‖1 + (X.history j).2‖ * cΓ) M :=
    D.item5ShellControl_rescale j hX _ hζX
  let line (Z : Item5PrescribedExpansion D) (x : P) (i : Fin k) := G Z x (bi i) (wi i)
  let U (i : Fin k) (x : P) := ‖item5ProductMark (line X x) (line Y x) i‖ * ∏ p, weight x p
  obtain ⟨hUs, hU⟩ : (∀ i, Summable (U i)) ∧
      (∑ i, ∑' x, U i x) ≤ (k : ℝ) * (factor * ζ ^ (k - 1) * C) :=
    X.pairedTreeLineBirth_rooted_sum_le_of_shell Y j hX hY hXY hd hc₁ hM a h root pivot y α β l m haxes
  have hw (x : P) : 0 ≤ ∏ p, weight x p :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hr (i : Fin k) (x : P) : 0 ≤ row i x := mul_nonneg (norm_nonneg _) (hw x)
  have hpoint (i : Fin k) (x : P) : row i x ≤ U i x * R := by
    have hbd := item5_integral_centeredLineBirth_norm_le_of_shell j hpaired
      (mul_nonneg (norm_nonneg _) hcΓ) a h α β (B x) (W x) haxes (G Y x) i
    dsimp only at hbd
    refine (mul_le_mul_of_nonneg_right hbd (hw x)).trans_eq ?_
    exact mul_right_comm _ _ _
  have hrs (i : Fin k) : Summable (row i) :=
    ((hUs i).mul_right R).of_nonneg_of_le (hr i) (hpoint i)
  refine ⟨hrs, ?_⟩
  calc
    _ ≤ ∑ i, ∑' x, U i x * R := Finset.sum_le_sum fun i _ =>
      (hrs i).tsum_le_tsum (hpoint i) ((hUs i).mul_right R)
    _ = (∑ i, ∑' x, U i x) * R := by simp only [tsum_mul_right, Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right hU
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hcost (ax : Option (Fin 2)) (leg : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s ax leg := by
        cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
      exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hcΓ) hs.le) _)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => hcost _ _) (Finset.prod_nonneg fun _ _ => hcost _ _))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
