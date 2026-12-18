-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedWickLineBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedWickCofactorBirth

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthChannelPrice
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage
import Mathlib.Tactic

/-! # Joint covariance birth mass at the original rooted Wick history -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem sum_covarianceMarks_split {k p : ℕ} {P : Type*}
    (f : Fin k ⊕ (Fin p × Fin p) → P → ENNReal) :
    (∑' x, ∑ mark, f mark x) =
      (∑ i, ∑' x, f (.inl i) x) + (∑' x, ∑ b, ∑ w, f (.inr (b, w)) x) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ENNReal.tsum_add]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- The complete line and residual-entry births on a fixed Wick history
have one joint position sum. The two birth types share the same product
of contracted leg prices and the same upper bound for field ratios. -/
theorem integratedCovarianceBirth_rooted_tsum_le_of_shell
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ)
    (hX : D.item5ShellControl j (X.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let k := h.1.val.toList.length
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm
      (y, x)).val
    let B (x : P) (i : Fin q) := (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
    let W (x : P) (i : Fin q) := (m i, (z x (Fin.castAdd n (Fin.natAdd q i))).2)
    let G (Z : Item5PrescribedExpansion D) (x : P) : Matrix (Fin q) (Fin q) ℂ := fun i u =>
      sineWickCovariance (Z.toPrimitive.paired j).value (α i) (β u) (B x i) (W x u)
    let weight (x : P) := ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z x) i).1 (wickLineSites h.2.val (Prod.snd ∘ z x) i).2)
    let row (x : P) (mark : Fin k ⊕ (Fin (q - k) × Fin (q - k))) := ENNReal.ofReal
      (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h t (G X x) (G Y x) (.inr mark)‖ * weight x)
    (∑' x, ∑ mark, row x mark) ≤
      ENNReal.ofReal (activity * ((r : ℝ) + (q - r : ℕ) ^ 2) *
        ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
        ((∏ i, item5CenteredLegCost (M * s) s (α i) (l i)) *
          ∏ i, item5CenteredLegCost (M * s) s (β i) (m i))) := by
  intro k s P z B W G weight row
  let e : ℝ := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
  let uOld := ‖1 + (X.history j).2‖
  let uNew := ‖1 + (Y.history j).2‖
  let u := max uOld uNew
  let p := q - k
  let f i := item5CenteredLegCost (M * s) s (α i) (l i)
  let f' i := item5CenteredLegCost (M * s) s (β i) (m i)
  let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
  let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
  let J := ∏ i : Fin k, f (bi i) * f' (wi i)
  let R := (∏ i, f (contractionResidualBlack h.2.val i)) *
    ∏ i, f' (contractionResidualWhite h.2.val i)
  let line := c₁ / s
  let gram := cΓ * s
  let L := (k : ℝ) * (e * u ^ (k - 1) * line ^ k) * (uOld * gram) ^ p
  let C := if p = 0 then 0 else (uNew * line) ^ k * ((p : ℝ) ^ 2 * (e * gram * (u * gram) ^ (p - 1)))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hf (ax : Option (Fin 2)) (leg : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hJR : 0 ≤ J * R := mul_nonneg
    (Finset.prod_nonneg fun i _ => mul_nonneg (hf _ _) (hf _ _))
    (mul_nonneg (Finset.prod_nonneg fun i _ => hf _ _) (Finset.prod_nonneg fun i _ => hf _ _))
  have hk : k = r := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hL : (∑ i, ∑' x, row x (.inl i)) ≤ ENNReal.ofReal (L * (J * R)) := by
    let κ' := κ * Real.sqrt (Real.sqrt 2)
    let W' (x : P) := ∏ i : Fin k, jetKernelOneStepLineWeight κ' s
      ((B x (bi i)).2 - (W x (wi i)).2)
    let v (i : Fin k) (x : P) :=
      ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h t (G X x) (G Y x) (.inr (.inl i))‖ * W' x
    have hv := X.integral_centeredLineBirth_rooted_sum_le_of_budget Y j hX hY hXY hζX hd h₁ hΓ hM
      a h root pivot y α β l m haxes
    change (∀ i, Summable (v i)) ∧ _ at hv
    have hweight (x : P) : weight x ≤ W' x := by
      apply Finset.prod_le_prod₀
      · exact fun _ _ => Real.exp_nonneg _
      · intro i _
        let E := wickLineSites h.2.val (Prod.snd ∘ z x) i
        change Real.exp (κ * conditionalRGScaledEdgeLength s E.1 E.2) ≤ _
        exact sourceWickEdgeWeight_le_lineWeight κ s hκ hs.le E.1 E.2
    have hdom (i : Fin k) (x : P) : row x (.inl i) ≤ ENNReal.ofReal (v i x) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg _))
    calc
      _ ≤ ∑ i, ∑' x, ENNReal.ofReal (v i x) :=
        Finset.sum_le_sum fun i _ => ENNReal.tsum_le_tsum (hdom i)
      _ = ENNReal.ofReal (∑ i, ∑' x, v i x) := by
        have hnonneg (i : Fin k) (x : P) : 0 ≤ v i x :=
          mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
        simp_rw [← ENNReal.ofReal_tsum_of_nonneg (hnonneg _) (hv.1 _)]
        exact (ENNReal.ofReal_sum_of_nonneg fun i _ => tsum_nonneg (hnonneg i)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (hv.2.trans_eq ?_)
        change (k : ℝ) * (e * u ^ (k - 1) * (∏ i : Fin k, line * f (bi i) * f' (wi i))) *
          ((uOld * cΓ * s) ^ p * R) = _
        rw [show (∏ i : Fin k, line * f (bi i) * f' (wi i)) = line ^ k * J by
          unfold J
          simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin], mul_assoc uOld]
        unfold L gram
        ac_rfl
  have hC : (∑' x, ∑ b : Fin p, ∑ w : Fin p, row x (.inr (b, w))) ≤ ENNReal.ofReal (C * (J * R)) := by
    by_cases hp : p = 0
    · have hempty : IsEmpty (Fin p) := by rw [hp]; infer_instance
      simp [C, hp]
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp
    let E := finCongr hp'.symm
    let term (x : P) (b w : Fin p) :=
      ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h t (G X x) (G Y x) (.inr (.inr (b, w)))‖
    let v (x : P) :=
      (∑ b : Fin (p' + 1), ∑ w : Fin (p' + 1), term x (E b) (E w)) * weight x
    have hv := X.integral_centeredCofactorBirth_rooted_sum_le_of_budget Y j hκ
      hX hY hXY hζX hζY hd hM hΓ a h root pivot y α β l m haxes hp'.symm
    change Summable v ∧ _ at hv
    have hw (x : P) : 0 ≤ weight x :=
      Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    have hnonneg (x : P) : 0 ≤ v x := mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (hw x)
    have hpoint (x : P) : (∑ b : Fin p, ∑ w : Fin p, row x (.inr (b, w))) = ENNReal.ofReal (v x) := by
      let F (b w : Fin p) := term x b w * weight x
      have hF (b w : Fin p) : 0 ≤ F b w := mul_nonneg (norm_nonneg _) (hw x)
      have he : v x = ∑ b : Fin p, ∑ w : Fin p, F b w := by
        change (∑ b, ∑ w, term x (E b) (E w)) * weight x = _
        simp only [Finset.sum_mul]
        calc
          _ = ∑ b : Fin (p' + 1), ∑ w : Fin p, F (E b) w :=
            Finset.sum_congr rfl fun b _ => E.sum_comp (F (E b))
          _ = _ := E.sum_comp (fun b => ∑ w : Fin p, F b w)
      rw [he, ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg fun w _ => hF b w)]
      exact Finset.sum_congr rfl fun b _ =>
        (ENNReal.ofReal_sum_of_nonneg (fun w _ => hF b w)).symm
    simp_rw [hpoint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hv.1]
    refine ENNReal.ofReal_le_ofReal (hv.2.trans_eq ?_)
    have hR :
        ((∏ i, f (contractionResidualBlack h.2.val (E i))) *
          ∏ i, f' (contractionResidualWhite h.2.val (E i))) = R := by
      unfold R
      exact congrArg₂ (· * ·) (E.prod_comp (fun i => f (contractionResidualBlack h.2.val i)))
        (E.prod_comp (fun i => f' (contractionResidualWhite h.2.val i)))
    change (∏ i : Fin k, ((uNew * c₁) / s) * f (bi i) * f' (wi i)) *
      (((p' + 1 : ℕ) : ℝ) ^ 2 * ((e * (cΓ * s)) * (u * cΓ * s) ^ p' * _)) = _
    rw [hR, show (uNew * c₁) / s = uNew * line by unfold line; ring, mul_assoc u,
      show (∏ i : Fin k, (uNew * line) * f (bi i) * f' (wi i)) = (uNew * line) ^ k * J by
        unfold J
        simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_pow]]
    have hC' : C = (uNew * line) ^ k * ((p : ℝ) ^ 2 * (e * gram * (u * gram) ^ (p - 1))) :=
      ite_eq_right hp
    rw [hC', hp']
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    unfold gram
    ring
  rw [sum_covarianceMarks_split (fun mark x => row x mark)]
  calc
    _ ≤ ENNReal.ofReal (L * (J * R)) + ENNReal.ofReal (C * (J * R)) := add_le_add hL hC
    _ = ENNReal.ofReal ((L + C) * (J * R)) := by
      rw [add_mul, ENNReal.ofReal_add] <;> dsimp [L, C, line, gram, e, u, uOld, uNew] <;> positivity
    _ ≤ _ := by
      have hprice := item5_covarianceBirth_pairedChannelPrice_le k p (norm_nonneg _)
        (norm_nonneg _) hU hUX hUY (div_nonneg h₁ hs.le) (mul_nonneg hΓ hs.le)
        (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)) hact
      change L + C ≤ _ at hprice
      have hjr : J * R = (∏ i, f i) * ∏ i, f' i :=
        wickHistory_slotFactor_product h.2.val (contractionHistory_le h.2.val) f f'
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hprice hJR).trans_eq (by
        rw [hjr, hk, show p = q - r from congrArg (q - ·) hk]))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
