-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColorFactor

import Mathlib.Tactic

/-! # Complete channel mass for ordinary covariance births -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyChildLabelMass)

private theorem weighted_color_sum_le_of_channelBounds {I Z : Type*} [Fintype I]
    (row : I → Z → ENNReal) {w C D B : ENNReal}
    (h : ∀ v : I, (∑' z, row v z) ≤ C * D)
    (hC : (∑ _ : I, w * C) ≤ B) :
    (∑ v : I, ∑' z, w * row v z) ≤ B * D := by
  simp only [ENNReal.tsum_mul_left]
  refine (Finset.sum_le_sum fun v _ => mul_le_mul_right (h v) w).trans ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left hC D

private theorem sum_const_ofReal_mul_le {I : Type*} [Fintype I] {W C B : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (h : (∑ _ : I, W * C) ≤ B) :
    (∑ _ : I, ENNReal.ofReal W * ENNReal.ofReal C) ≤ ENNReal.ofReal B := by
  simpa only [ENNReal.ofReal_mul hW,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hW hC)] using ENNReal.ofReal_le_ofReal h

/-- The retained-pinned covariance-birth sum at one color uses the
degree-weighted empty-child arrays, with the tag placed on one child.
Both the tree-line and residual-entry selections occur in this sum. -/
theorem ordinaryBirthCovariance_color_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j r : ℕ)
    {κ τ b c₁ cΓ M d U L activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hb : 0 < b)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U) (hL : 0 < L)
    (hUP : ‖1 + (P.history (j + 1)).2‖ ≤ U) (hUQ : ‖1 + (Q.history (j + 1)).2‖ ≤ U)
    (hLQ : L ≤ ‖1 + (Q.history (j + 1)).2‖)
    (hact : ‖1 + (Q.history (j + 1)).2‖ * d + ‖(Q.history (j + 1)).2 - (P.history (j + 1)).2‖ ≤ activity)
    (W : JetKernelOneStepColorDatum (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (hc : ∀ i, c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
    let _H : Hist (j + 1) := fun i => old.history i.val
    let _K : Hist (j + 1) := fun i => new.history i.val
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let n := W.external
    let q := W.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) W.nonconstant⟩
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select ts
    let B (p i : Fin (r + 2)) := emptyChildLabelMass new new j F κ τ b (M * s) (keep p i)
      (i + 1) i (c i)
    (∀ p i, Item5OrdinaryRow.mass
      (new.inheritedOrdinaryRegularRows new (j + 1) F τ (keep p i) (i + 1) i) κ b s s < ⊤) →
    (D.loc = .taylor → ∀ p i, Item5OrdinaryRow.mass
      (fun v => new.inheritedTaylorChild new (j + 1) F τ (keep p i) (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑ h : ChannelIx W.family,
      ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
          ordinaryCovariancePlacedRow old new j r κ τ F select W c h z.val) ≤
      if r + 1 ≤ q then ENNReal.ofReal
        (activity * ((r + 1 + (q - (r + 1)) ^ 2 : ℕ) : ℝ) *
          sineBranchWeight W (1 / Real.sqrt (2 * L))
            (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) *
          ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B p i (W.degree i) l else 0
      else 0 := by
  intro old new H K s t n q pin select keep B hreg htay
  let I := ChannelIx W.family
  by_cases hI : Nonempty I
  swap
  · let empty : IsEmpty I := not_nonempty_iff.mp hI
    exact le_trans (by change (∑ h : I, _) ≤ 0; simp) bot_le
  obtain ⟨h₀⟩ := hI
  have hq : r + 1 ≤ q := (renormalizedVertexBBF_residual_degree h₀.1.property h₀.2.val).2.1
  rw [ite_eq_left hq]
  let a := W.family
  let ζ := 1 + KernelChart.z K
  let g i := sineBranchDegreeWeight b s (a.words i).length
  let Q₀ i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
  let G := (U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (q - (r + 1))
  let price := activity * (((r + 1 : ℕ) : ℝ) + (q - (r + 1) : ℕ) ^ 2)
  let C := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
    (price * G) * (∏ i, (g i)⁻¹) * ∏ i, Q₀ i
  let D₀ := ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B p i (W.degree i) l else 0
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hζ : ζ = 1 + (Q.history (j + 1)).2 := by
    change 1 + (if j + 1 < j + 2 then Q.history (j + 1) else P.history (j + 1)).2 = _
    rw [ite_eq_left (Nat.lt_succ_self _)]
  have hact₀ : 0 ≤ activity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hlabels (h : I) :
      (∑' z : Z, ordinaryCovariancePlacedRow old new j r κ τ F select W c h z.val) ≤
        ENNReal.ofReal C * D₀ :=
    ordinaryCovariancePlacedRow_labels_le_of_shell P Q j r hκ hτ hb hP hQ hPQ hζP hζQ
      hd h₁ hΓ hM hU hUP hUQ hact W c hc F tags tag hreg htay h
  let weight := b ^ n / n.factorial * (s / 2) ^ ((n : ℝ) / 2 - 2)
  have hweight : ENNReal.ofReal weight =
      ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ := by
    have hf : 0 < (n.factorial : ℝ) := by positivity
    unfold weight
    rw [show b ^ n / (n.factorial : ℝ) * (s / 2) ^ ((n : ℝ) / 2 - 2) =
        b ^ n * t ^ ((n : ℝ) / 2 - 2) * (n.factorial : ℝ)⁻¹ by rw [ht]; ring]
    rw [ENNReal.ofReal_mul (by rw [ht]; positivity), ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast]
  let cap := sineBranchWeight W (1 / Real.sqrt (2 * L))
    (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)
  let N := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖
  let g' (i : Fin (r + 2)) := b ^ (a.words i).length / ((a.words i).length.factorial : ℝ) *
    s ^ (((a.words i).length : ℝ) / 2 - 2)
  have hg (i : Fin (r + 2)) : g' i = g i := by
    unfold g' g sineBranchDegreeWeight
    ring
  have hprod : (∏ i, (g' i)⁻¹) = ∏ i, (g i)⁻¹ :=
    Finset.prod_congr rfl fun i _ => congrArg Inv.inv (hg i)
  have hfactor (w n p g₀ q₀ : ℝ) : w * n * p * g₀ * q₀ = w * (n * p * g₀ * q₀) := by
    simp only [mul_assoc]
  have hraw := item5_ordinaryCovariance_colorFactor_le W h₀ (b := b) (s := s)
    (c₁ := c₁) (cΓ := cΓ) (L := L) (U := U) (activity := activity)
    ζ hb hs h₁ hΓ hL (zero_le_one.trans hU) (hζ.symm ▸ hLQ) hact₀
  have hreal : (∑ _ : I, weight * N * (price * G) * (∏ i, (g' i)⁻¹) * ∏ i, Q₀ i) ≤
      price * cap := by
    with_reducible exact hraw
  rw [hprod, hfactor] at hreal
  have hw : 0 ≤ weight := by unfold weight; positivity
  have hC : 0 ≤ C := by
    unfold C price G g sineBranchDegreeWeight Q₀
    positivity
  have hsum := sum_const_ofReal_mul_le hw hC hreal
  let A (h : I) (z : Z) := ordinaryCovariancePlacedRow old new j r κ τ F select W c h z.val
  have h := weighted_color_sum_le_of_channelBounds A
    (w := ENNReal.ofReal weight) (C := ENNReal.ofReal C) (D := D₀)
    (B := ENNReal.ofReal (price * cap)) hlabels hsum
  have hprice : price = activity * ((r + 1 + (q - (r + 1)) ^ 2 : ℕ) : ℝ) := by
    unfold price
    push_cast
    rfl
  have hprice' : ENNReal.ofReal (price * sineBranchWeight W (1 / Real.sqrt (2 * L))
      (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) =
      ENNReal.ofReal (activity * ((r + 1 + (q - (r + 1)) ^ 2 : ℕ) : ℝ) *
        sineBranchWeight W (1 / Real.sqrt (2 * L))
          (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) :=
    congrArg (fun x : ℝ => ENNReal.ofReal (x * sineBranchWeight W (1 / Real.sqrt (2 * L))
      (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) hprice
  have h' := h.trans_eq (congrArg (fun v : ENNReal => v * D₀) hprice')
  with_reducible exact hweight ▸ h'

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
