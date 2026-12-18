-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCofactorBirthMass

/-! # The sum of the residual-entry births at one complete Wick label -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum the individually integrated residual-entry marks in the original
Wick channel. The removed row and column are restored in the two leg
products, so the only selection cost is the square of the residual
dimension. -/
theorem Item5PrescribedExpansion.integral_centeredCofactorBirth_sum_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {r q n k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (axis axis' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, axis i = none) ∧ (∀ i, axis' i = none))
    (hr : k + 1 = q - h.1.val.toList.length) :
    let e := finCongr hr
    let s := infraredScale D.shell j
    let C (Z : Item5PrescribedExpansion D) : Matrix (Fin q) (Fin q) ℂ := fun i j' =>
      sineWickCovariance (Z.toPrimitive.paired j).value (axis i) (axis' j') (l i) (m j')
    let line (i : Fin h.1.val.toList.length) :=
      C Y (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)
    let b₀ := contractionResidualBlack h.2.val ∘ e
    let w₀ := contractionResidualWhite h.2.val ∘ e
    let B i := item5CenteredLegCost (M * s) s (axis (b₀ i)) (l (b₀ i)).1
    let W i := item5CenteredLegCost (M * s) s (axis' (w₀ i)) (m (w₀ i)).1
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    (∑ b : Fin (k + 1), ∑ w : Fin (k + 1),
      ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u (C X) (C Y) (.inr (.inr (e b, e w)))‖) ≤
      ‖∏ i, line i‖ *
        (((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k * ((∏ i, B i) * ∏ i, W i))) := by
  intro e s C line b₀ w₀ B W ζ rel
  let G := ζ * cΓ * s
  let cap := rel * G ^ k * ((∏ i, B i) * ∏ i, W i)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans (le_max_left _ _)
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg hζ hΓ) hs
  have hpow : (√G) ^ k * (√G) ^ k = G ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hG]
  have hprice (b w : Fin (k + 1)) :
      (rel * B b * W w) *
        ((∏ i, √G * B (b.succAbove i)) * ∏ i, √G * W (w.succAbove i)) = cap := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ = rel * ((√G) ^ k * (√G) ^ k) *
          ((B b * ∏ i, B (b.succAbove i)) * (W w * ∏ i, W (w.succAbove i))) := by ac_rfl
      _ = cap := by
        rw [hpow, ← Fin.prod_univ_succAbove B b, ← Fin.prod_univ_succAbove W w]
  have hatom (b w : Fin (k + 1)) :
      ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u (C X) (C Y) (.inr (.inr (e b, e w)))‖ ≤
        ‖∏ i, line i‖ * cap :=
    (X.integral_centeredCofactorBirth_norm_le_of_budget Y j hX hY hXY hζX hζY
      hM hΓ a h axis axis' l m haxes hr b w).trans_eq
      (congrArg (‖∏ i, line i‖ * ·) (hprice b w))
  calc
    _ ≤ ∑ _b : Fin (k + 1), ∑ _w : Fin (k + 1), ‖∏ i, line i‖ * cap :=
      Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun w _ => hatom b w))
    _ = _ := by
      change _ = ‖∏ i, line i‖ * (((k + 1 : ℕ) : ℝ) ^ 2 * cap)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
