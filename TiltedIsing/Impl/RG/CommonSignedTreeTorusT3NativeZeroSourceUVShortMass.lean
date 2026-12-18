-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
import Mathlib.Tactic

/-! # Short source-free ultraviolet history mass with grouped cofactors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

noncomputable section

/-- Spend the tail of one covariance image for either a selected line
or a residual entry. The intact determinant and marked-column bounds
can include the product of the patch determinants. The resulting count
is linear in the selected lines and quadratic in the residual pairs. -/
theorem vacuumPinnedShortHistory_mass_le_of_imageTails
    {Γ : Type} {V : Type*} [AddCommGroup Γ] [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length)
    (sign : ℂ) (amp : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ) (shift : V → Γ)
    (hAbs : ∀ a d, Summable (fun γ => ‖image a d γ‖))
    (M : Fin tree.toList.length → ℝ) (W : ℝ) (δ P₀ Gl Gr : ℝ)
    (hδ : 0 ≤ δ) (hP₀ : 0 ≤ P₀) :
    let L : Matrix (Fin q) (Fin q) ℂ :=
      fun a d => image a d (shift (b a) - shift (w d))
    let F (X : Matrix (Fin q) (Fin q) ℂ) (l : Fin tree.toList.length) :=
      X (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)
    let R := Fin (q - tree.toList.length)
    let tail (a d : Fin q) := ∑' γ : {γ : Γ // γ ≠ 0},
      ‖image a d (shift (b a) - shift (w d) + γ.val)‖
    (∀ l, ‖F C l‖ ≤ M l ∧ ‖F L l‖ ≤ M l ∧
      ‖F C l - F L l‖ ≤ δ * M l) →
    (∀ i j : R, tail (contractionResidualBlack hist i) (contractionResidualWhite hist j) ≤ δ * W) →
    ‖outerResidualIntegral tree b w hist C‖ * P₀ ≤ Gl →
    (∀ i j : R, ‖shellResidualMarkedColumn tree b w hist C L j (Pi.single i 1)‖ * P₀ ≤ Gr) →
    let row := vacuumShortLiftChanges tree b w hist sign amp C image shift
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * P₀ ≤ δ * (‖sign * ∏ v, amp v‖ * ∏ l, M l) *
        ((tree.toList.length : ℝ) * Gl + ((q-tree.toList.length : ℕ) : ℝ)^2 * (W * Gr)) := by
  intro L F R tail hLine hResidual hGl hGr row
  let Z := {γ : Γ // γ ≠ 0}
  let A := ‖sign * ∏ v, amp v‖
  let dif (a d : Fin q) (γ : Γ) := image a d (shift (b a) - shift (w d) + γ)
  have hDifAbs (a d : Fin q) : Summable (fun γ => ‖dif a d γ‖) :=
    (hAbs a d).comp_injective (fun _ _ h => add_left_cancel h)
  have hTail (a d : Fin q) : Summable (fun γ : Z => ‖dif a d γ.val‖) :=
    (hDifAbs a d).comp_injective Subtype.val_injective
  have hM (l : Fin tree.toList.length) : 0 ≤ M l :=
    (norm_nonneg _).trans (hLine l).1
  let base := δ * (A * ∏ l, M l)
  have hl (l : Fin tree.toList.length) : ‖row (.inr (.inl l))‖ * P₀ ≤ base * Gl := by
    have hStep := vacuumShortSelectedLine_norm_le_of_imageMass l (F C) (F L) (hLine l).2.2
    have hProd :
        (∏ j ∈ Finset.univ.erase l, ‖if j < l then F L j else F C j‖) ≤
          ∏ j ∈ Finset.univ.erase l, M j := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      split_ifs
      · exact (hLine j).2.1
      · exact (hLine j).1
    have hT := hStep.trans (mul_le_mul_of_nonneg_left hProd (mul_nonneg hδ (hM l)))
    rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at hT
    change ‖(sign * ∏ v, amp v) * outerFirstChangedFactor (F C) (F L) l *
      outerResidualIntegral tree b w hist C‖ * P₀ ≤ _
    simp only [norm_mul]
    calc
      _ = (A * ‖outerFirstChangedFactor (F C) (F L) l‖) *
          (‖outerResidualIntegral tree b w hist C‖ * P₀) := by simp only [A, norm_mul]; ring
      _ ≤ (A * (δ * ∏ j, M j)) * Gl := mul_le_mul
          (mul_le_mul_of_nonneg_left hT (norm_nonneg _)) hGl
          (mul_nonneg (norm_nonneg _) hP₀)
          (mul_nonneg (norm_nonneg _) (mul_nonneg hδ (Finset.prod_nonneg fun l _ => hM l)))
      _ = _ := by dsimp only [base]; ring
  have hr (i : R × R) :
      Summable (fun γ : Z => ‖row (.inr (.inr (i,γ)))‖) ∧
      (∑' γ : Z, ‖row (.inr (.inr (i,γ)))‖ * P₀) ≤ base * (W * Gr) := by
    let a := contractionResidualBlack hist i.1
    let d := contractionResidualWhite hist i.2
    let cof := shellResidualMarkedColumn tree b w hist C L i.2 (Pi.single i.1 1)
    let phase := (sign * ∏ v, amp v) * ∏ l, F L l
    have he (γ : Z) : ‖row (.inr (.inr (i,γ)))‖ = (‖phase‖ * ‖cof‖) * ‖dif a d γ.val‖ := by
      change ‖phase * (dif a d γ.val * cof)‖ = _
      simp only [norm_mul]
      ring
    simp_rw [he]
    refine ⟨(hTail a d).mul_left _, ?_⟩
    have hphase : ‖phase‖ ≤ A * ∏ l, M l := by
      rw [show ‖phase‖ = A * ∏ l, ‖F L l‖ by simp only [phase, A, norm_mul, norm_prod]]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => (hLine l).2.1))
        (norm_nonneg _)
    rw [tsum_mul_right, tsum_mul_left]
    change ((‖phase‖ * ‖cof‖) * tail a d) * P₀ ≤ _
    calc
      _ = (‖phase‖ * tail a d) * (‖cof‖ * P₀) := by ring
      _ ≤ ((A * ∏ l, M l) * (δ * W)) * Gr := by
        refine mul_le_mul ?_ (hGr i.1 i.2) (mul_nonneg (norm_nonneg _) hP₀) ?_
        · exact mul_le_mul hphase (hResidual i.1 i.2) (tsum_nonneg fun _ => norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l _ => hM l))
        · exact mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l _ => hM l))
            ((tsum_nonneg fun _ => norm_nonneg _).trans (hResidual i.1 i.2))
      _ = _ := by dsimp only [base]; ring
  have hRows : Summable (fun u => ‖row u‖) :=
    Summable.sum _ Summable.of_finite (Summable.sum _ Summable.of_finite
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun i => (hr i).1, Summable.of_finite⟩))
  have h := sum_short_marks
    (fun u : Fin ne ⊕ Fin tree.toList.length ⊕ (R × R) × Z => ‖row u‖ * P₀)
    (fun _ => mul_nonneg (norm_nonneg _) hP₀)
    (fun v => by
      rw [show row (.inl v) = 0 from
        vacuumShortLiftChanges_endpoint_eq_zero tree b w hist sign amp C image shift v,
        norm_zero, zero_mul])
    (a := base * Gl) (b := base * (W * Gr)) hl
    (fun i => ⟨(hr i).1.mul_right P₀, (hr i).2⟩)
  rw [tsum_mul_right] at h
  refine ⟨hRows, h.2.trans_eq ?_⟩
  simp only [R, Fintype.card_fin]
  ring

end

end TiltedIsing.Impl.RG.Packet3
