-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedLineBirth

/-! # Sum the paired covariance line births at a complete branching label -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Summing over the original tree-line choices costs the number of
lines. Each unchanged line pays at most the larger field-unit factor.
The changed line keeps the separate relative covariance and ratio costs. -/
theorem pairedTreeLineBirth_sum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j k : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M)
    (l m : Fin k → JetLeg) (α β : Fin k → Option (Fin 2))
    (u v : Fin k → Pt) (rev : Fin k → Bool)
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
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let factor := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    (∑ i, ∑' x : Fin k → Pt,
      ‖item5ProductMark (fun p => line X p (x p)) (fun p => line Y p (x p)) i‖ *
        (∏ p, w p (x p))) ≤ (k : ℝ) * (factor * ζ ^ (k - 1) * ∏ p, C p) := by
  intro s left right line w C ζ factor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost (axis : Option (Fin 2)) (a : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s axis a := by
    change 0 ≤ axis.elim 1 (fun _ => M * s) * s ^ a.2.order
    cases axis with
    | none => exact mul_nonneg zero_le_one (pow_nonneg hs.le _)
    | some _ => exact mul_nonneg (mul_nonneg hM hs.le) (pow_nonneg hs.le _)
  have hC : 0 ≤ ∏ p, C p := Finset.prod_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (div_nonneg hc₁ hs.le) (hcost (α p) (l p))) (hcost (β p) (m p))
  have hfactor : 0 ≤ factor :=
    add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)
  calc
    _ ≤ ∑ _i : Fin k, factor * ζ ^ (k - 1) * ∏ p, C p := by
      apply Finset.sum_le_sum
      intro i _
      refine (X.pairedProductLineBirth_sum_le_of_shell Y j k hX hY hXY l m α β u v rev i haxes).2.trans ?_
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ hfactor
      calc
        _ ≤ ∏ _p ∈ Finset.univ.erase i, ζ := by
          apply Finset.prod_le_prod₀
          · intro p _
            split <;> exact norm_nonneg _
          · intro p _
            split
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = ζ ^ (k - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
