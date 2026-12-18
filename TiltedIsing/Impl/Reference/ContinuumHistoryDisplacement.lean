-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumResidualDisplacement
public import TiltedIsing.Impl.Reference.ContinuumResidualTree
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceResidualDisplacement
import Mathlib.Tactic

/-! # The moved contracted occurrence in a signed planar receiving history -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The signed covariance used by the BBF formula on the absorbed planar shell. -/
@[expose] noncomputable def absorbedPlanarShellCovariance (P : GMT20Parameters)
    (c : ℝ) (j : ℕ) (z : ℂ) {q : ℕ} (u v : Fin q → ℤˣ × (ℝ × ℝ)) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun k l => -absorbedPlanarShellEntry P c j z (u k) (v l)

/-- The forest residual for a displaced black occurrence keeps the
same signed determinant and the same surviving index set (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_absorbedPlanarShell_residualDet_moveBlack_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {q : ℕ} (u v : Fin q → ℤˣ × (ℝ × ℝ)) (S : Finset (ForestPair V))
    (b w : Fin q → V) (t : S → ℝ) (H : ContractionHistory q S.toList.length)
    (i : Fin (q - S.toList.length)) (x : ℝ × ℝ) :
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z (Function.update u (contractionResidualBlack H i) ((u (contractionResidualBlack H i)).1, x)) v
    let d := 2 * (c * ((2 : ℝ)^j)⁻¹) * ‖x - (u (contractionResidualBlack H i)).2‖
    ‖(wickResidualMatrix S b w C' t H).det - (wickResidualMatrix S b w C t H).det‖ ≤
      d * ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹) ^ (q - S.toList.length) := by
  intro C C' d
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S t)
  let r := contractionResidualBlack H
  let s := contractionResidualWhite H
  let M (a d : Fin (q - S.toList.length) → ℤˣ × (ℝ × ℝ)) :
      Matrix (Fin (q - S.toList.length)) (Fin (q - S.toList.length)) ℂ :=
    Matrix.of fun k l => ⟪F (b (r k)), F (w (s l))⟫_ℂ * absorbedPlanarShellEntry P c j z (a k) (d l)
  have hmat (a d : Fin q → ℤˣ × (ℝ × ℝ)) :
      wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z a d) t H = -M (a ∘ r) (d ∘ s) := by
    ext k l
    simp only [wickResidualMatrix, absorbedPlanarShellCovariance, M, Matrix.of_apply,
      Matrix.neg_apply, hF, Function.comp_apply, mul_neg, r, s]
  have hup : (Function.update u (contractionResidualBlack H i) ((u (contractionResidualBlack H i)).1, x)) ∘ r =
      Function.update (u ∘ r) i ((u (r i)).1, x) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [r]
    · have hne : r k ≠ r i := fun he => hk (r.injective he)
      simp only [Function.comp_apply, Function.update_of_ne hk, ← show r i = contractionResidualBlack H i by rfl,
        Function.update_of_ne hne]
  change ‖(wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z (Function.update u (contractionResidualBlack H i) ((u (contractionResidualBlack H i)).1, x)) v) t H).det -
    (wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z u v) t H).det‖ ≤ _
  rw [hmat, hmat, hup, Matrix.det_neg, Matrix.det_neg, ← mul_sub, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_det_absorbedPlanarShell_displaceRow_le P hc hz j (u ∘ r) (v ∘ s)
    (F ∘ b ∘ r) (F ∘ w ∘ s) (fun k => hF₁ _) (fun l => hF₁ _) i x

/-- The forest residual for a displaced white occurrence keeps the
same signed determinant and the same surviving index set (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_absorbedPlanarShell_residualDet_moveWhite_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {q : ℕ} (u v : Fin q → ℤˣ × (ℝ × ℝ)) (S : Finset (ForestPair V))
    (b w : Fin q → V) (t : S → ℝ) (H : ContractionHistory q S.toList.length)
    (i : Fin (q - S.toList.length)) (x : ℝ × ℝ) :
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z u (Function.update v (contractionResidualWhite H i) ((v (contractionResidualWhite H i)).1, x))
    let d := 2 * (c * ((2 : ℝ)^j)⁻¹) * ‖x - (v (contractionResidualWhite H i)).2‖
    ‖(wickResidualMatrix S b w C' t H).det - (wickResidualMatrix S b w C t H).det‖ ≤
      d * ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹) ^ (q - S.toList.length) := by
  intro C C' d
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S t)
  let r := contractionResidualBlack H
  let s := contractionResidualWhite H
  let M (a d : Fin (q - S.toList.length) → ℤˣ × (ℝ × ℝ)) :
      Matrix (Fin (q - S.toList.length)) (Fin (q - S.toList.length)) ℂ :=
    Matrix.of fun k l => ⟪F (b (r k)), F (w (s l))⟫_ℂ * absorbedPlanarShellEntry P c j z (a k) (d l)
  have hmat (a d : Fin q → ℤˣ × (ℝ × ℝ)) :
      wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z a d) t H = -M (a ∘ r) (d ∘ s) := by
    ext k l
    simp only [wickResidualMatrix, absorbedPlanarShellCovariance, M, Matrix.of_apply,
      Matrix.neg_apply, hF, Function.comp_apply, mul_neg, r, s]
  have hup : (Function.update v (contractionResidualWhite H i) ((v (contractionResidualWhite H i)).1, x)) ∘ s =
      Function.update (v ∘ s) i ((v (s i)).1, x) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [s]
    · have hne : s k ≠ s i := fun he => hk (s.injective he)
      simp only [Function.comp_apply, Function.update_of_ne hk, ← show s i = contractionResidualWhite H i by rfl,
        Function.update_of_ne hne]
  change ‖(wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z u (Function.update v (contractionResidualWhite H i) ((v (contractionResidualWhite H i)).1, x))) t H).det -
    (wickResidualMatrix S b w (absorbedPlanarShellCovariance P c j z u v) t H).det‖ ≤ _
  rw [hmat, hmat, hup, Matrix.det_neg, Matrix.det_neg, ← mul_sub, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_det_absorbedPlanarShell_displaceCol_le P hc hz j (u ∘ r) (v ∘ s)
    (F ∘ b ∘ r) (F ∘ w ∘ s) (fun k => hF₁ _) (fun l => hF₁ _) i x

private theorem norm_markedDensity_sub_eq {V : Type*} [LinearOrder V]
    [Fintype V] {q n d : ℕ} (A : GaussianOccurrenceFamily V (q + q + n))
    (e : Fin n → GeneratorSpace d) (a : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (C C' : Matrix (Fin q) (Fin q) ℂ) :
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let F (D : Matrix (Fin q) (Fin q) ℂ) :=
      contractionCovarianceProduct D H *
        ∫ t in cube, (wickResidualMatrix S A.blackVertex A.whiteVertex D t H).det
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ =
      ‖F C' - F C‖ * ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖ := by
  intro cube F
  let σ := A.wickSign * (contractionHistorySign H : ℂ)
  let E := (monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)
  have hσ : ‖σ‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [show σ = _ by unfold σ; rw [hε], norm_mul, firstTree_unitSign_norm,
      firstTree_unitSign_norm, one_mul]
  have hp (D : Matrix (Fin q) (Fin q) ℂ) :
      referenceUV_markedDensity A id id e D a S H = σ * F D * E := by
    simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul, σ, F, E, cube,
      mul_assoc]
  rw [hp, hp, ← sub_mul, ← mul_sub, norm_mul, norm_mul, hσ, one_mul]

/-- Add a tangent to one selected covariance entry. In the signed
difference the unmarked selected entries and the complete residual
determinant stay at the original covariance. -/
theorem norm_absorbedPlanarShell_markedDensity_addSelected_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (a : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (u v : Fin q → ℤˣ × (ℝ × ℝ))
    (k : Fin S.toList.length) (dC : ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let l := jetKernelOneStepHistoryWhiteEmbedding H k
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := C.updateRow i (fun t => if t = l then C i t + dC else C i t)
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹
    let K := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ ≤
      ‖dC‖ *
        (∏ f ∈ Finset.univ.erase k,
          ‖C (jetKernelOneStepHistoryBlackEmbedding H f) (jetKernelOneStepHistoryWhiteEmbedding H f)‖) *
        Γ ^ (q - S.toList.length) * K := by
  intro i l C C' Γ K
  rw [norm_markedDensity_sub_eq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C C' H
    (wickSpanningTrees_isTree hS).isAcyclic
  intro t
  have hstep := sourceHistory_sub_updateRow_selected S A.blackVertex A.whiteVertex C t H k
    (fun h => if h = l then C i h + dC else C i h)
  change contractionCovarianceProduct C' H * (wickResidualMatrix S A.blackVertex A.whiteVertex C' t H).det -
    contractionCovarianceProduct C H * (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det =
    ((if l = l then C i l + dC else C i l) - C i l) *
      (∏ f ∈ Finset.univ.erase k, C (jetKernelOneStepHistoryBlackEmbedding H f)
        (jetKernelOneStepHistoryWhiteEmbedding H f)) *
      (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det at hstep
  rw [if_pos rfl, add_sub_cancel_left] at hstep
  rw [hstep, norm_mul, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Γ, div_eq_mul_inv, C, absorbedPlanarShellCovariance] using
    norm_absorbedPlanarShell_residualDet_le P hc hz j u v S A.blackVertex A.whiteVertex t H

/-- When a black source occurrence moves on a selected line, the signed
history difference charges that line once and keeps the full residual Gram bound. -/
theorem norm_absorbedPlanarShell_markedDensity_moveBlack_selected_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (a : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (u v : Fin q → ℤˣ × (ℝ × ℝ))
    (k : Fin S.toList.length) (x : ℝ × ℝ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z (Function.update u i ((u i).1, x)) v
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹
    let K := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ ≤
      ‖C' (jetKernelOneStepHistoryBlackEmbedding H k) (jetKernelOneStepHistoryWhiteEmbedding H k) -
          C (jetKernelOneStepHistoryBlackEmbedding H k) (jetKernelOneStepHistoryWhiteEmbedding H k)‖ *
        (∏ f ∈ Finset.univ.erase k,
          ‖C (jetKernelOneStepHistoryBlackEmbedding H f) (jetKernelOneStepHistoryWhiteEmbedding H f)‖) * Γ ^ (q - S.toList.length) * K := by
  intro i C C' Γ K
  rw [norm_markedDensity_sub_eq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C C' H
    (wickSpanningTrees_isTree hS).isAcyclic
  intro t
  have hupdate : C' = C.updateRow i (fun l => -absorbedPlanarShellEntry P c j z ((u i).1, x) (v l)) := by
    ext k l
    by_cases h : k = i
    · subst k
      simp [C', absorbedPlanarShellCovariance, Matrix.updateRow_apply]
    · simp [C', C, absorbedPlanarShellCovariance, Matrix.updateRow_apply, h]
  rw [hupdate, sourceHistory_sub_updateRow_selected, norm_mul, norm_mul, norm_prod, Matrix.updateRow_self]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Γ, div_eq_mul_inv, C, absorbedPlanarShellCovariance] using
    norm_absorbedPlanarShell_residualDet_le P hc hz j u v S A.blackVertex A.whiteVertex t H

/-- When a black source occurrence moves in the residual determinant, the signed
history difference charges its Gram displacement and keeps all the selected lines. -/
theorem norm_absorbedPlanarShell_markedDensity_moveBlack_residual_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (a : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (u v : Fin q → ℤˣ × (ℝ × ℝ))
    (k : Fin (q - S.toList.length)) (x : ℝ × ℝ) :
    let i := contractionResidualBlack H k
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z (Function.update u i ((u i).1, x)) v
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹
    let K := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ ≤
      ‖contractionCovarianceProduct C H‖ *
        ((2 * (c * ((2 : ℝ)^j)⁻¹) * ‖x - (u i).2‖) * Γ ^ (q - S.toList.length)) * K := by
  intro i C C' Γ K
  rw [norm_markedDensity_sub_eq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C C' H
    (wickSpanningTrees_isTree hS).isAcyclic
  intro t
  have hupdate : C' = C.updateRow i (fun l => -absorbedPlanarShellEntry P c j z ((u i).1, x) (v l)) := by
    ext k l
    by_cases h : k = i
    · subst k
      simp [C', absorbedPlanarShellCovariance, Matrix.updateRow_apply]
    · simp [C', C, absorbedPlanarShellCovariance, Matrix.updateRow_apply, h]
  have heq : contractionCovarianceProduct C' H = contractionCovarianceProduct C H := by
    rw [hupdate, jetKernelOneStep_history_covariance_prod, jetKernelOneStep_history_covariance_prod]
    apply Finset.prod_congr rfl
    intro f _
    have hne : jetKernelOneStepHistoryBlackEmbedding H f ≠ i := by
      intro he
      dsimp only [i] at he
      exact contractionResidualBlack_not_mem H k (he ▸ List.get_mem _ _)
    rw [Matrix.updateRow_ne hne]
  rw [heq, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_absorbedPlanarShell_residualDet_moveBlack_le P hc hz j u v S
      A.blackVertex A.whiteVertex t H k x) (norm_nonneg _)

/-- When a white source occurrence moves on a selected line, the signed
history difference charges that line once and keeps the full residual Gram bound. -/
theorem norm_absorbedPlanarShell_markedDensity_moveWhite_selected_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (a : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (u v : Fin q → ℤˣ × (ℝ × ℝ))
    (k : Fin S.toList.length) (x : ℝ × ℝ) :
    let i := jetKernelOneStepHistoryWhiteEmbedding H k
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z u (Function.update v i ((v i).1, x))
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹
    let K := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ ≤
      ‖C' (jetKernelOneStepHistoryBlackEmbedding H k) (jetKernelOneStepHistoryWhiteEmbedding H k) -
          C (jetKernelOneStepHistoryBlackEmbedding H k) (jetKernelOneStepHistoryWhiteEmbedding H k)‖ *
        (∏ f ∈ Finset.univ.erase k,
          ‖C (jetKernelOneStepHistoryBlackEmbedding H f) (jetKernelOneStepHistoryWhiteEmbedding H f)‖) * Γ ^ (q - S.toList.length) * K := by
  intro i C C' Γ K
  rw [norm_markedDensity_sub_eq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C C' H
    (wickSpanningTrees_isTree hS).isAcyclic
  intro t
  have hupdate : C' = C.updateCol i (fun k => -absorbedPlanarShellEntry P c j z (u k) ((v i).1, x)) := by
    ext k l
    by_cases h : l = i
    · subst l
      simp [C', absorbedPlanarShellCovariance]
    · simp [C', C, absorbedPlanarShellCovariance, h]
  rw [hupdate, sourceHistory_sub_updateCol_selected, norm_mul, norm_mul, norm_prod, Matrix.updateCol_self]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Γ, div_eq_mul_inv, C, absorbedPlanarShellCovariance] using
    norm_absorbedPlanarShell_residualDet_le P hc hz j u v S A.blackVertex A.whiteVertex t H

/-- When a white source occurrence moves in the residual determinant, the signed
history difference charges its Gram displacement and keeps all the selected lines. -/
theorem norm_absorbedPlanarShell_markedDensity_moveWhite_residual_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (a : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (u v : Fin q → ℤˣ × (ℝ × ℝ))
    (k : Fin (q - S.toList.length)) (x : ℝ × ℝ) :
    let i := contractionResidualWhite H k
    let C := absorbedPlanarShellCovariance P c j z u v
    let C' := absorbedPlanarShellCovariance P c j z u (Function.update v i ((v i).1, x))
    let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * ((2 : ℝ)^j)⁻¹
    let K := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ n e)‖
    ‖referenceUV_markedDensity A id id e C' a S H - referenceUV_markedDensity A id id e C a S H‖ ≤
      ‖contractionCovarianceProduct C H‖ *
        ((2 * (c * ((2 : ℝ)^j)⁻¹) * ‖x - (v i).2‖) * Γ ^ (q - S.toList.length)) * K := by
  intro i C C' Γ K
  rw [norm_markedDensity_sub_eq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C C' H
    (wickSpanningTrees_isTree hS).isAcyclic
  intro t
  have hupdate : C' = C.updateCol i (fun k => -absorbedPlanarShellEntry P c j z (u k) ((v i).1, x)) := by
    ext k l
    by_cases h : l = i
    · subst l
      simp [C', absorbedPlanarShellCovariance]
    · simp [C', C, absorbedPlanarShellCovariance, h]
  have heq : contractionCovarianceProduct C' H = contractionCovarianceProduct C H := by
    rw [hupdate, jetKernelOneStep_history_covariance_prod, jetKernelOneStep_history_covariance_prod]
    apply Finset.prod_congr rfl
    intro f _
    have hne : jetKernelOneStepHistoryWhiteEmbedding H f ≠ i := by
      intro he
      dsimp only [i] at he
      apply contractionResidualBlack_not_mem (sourceHistorySwap H) k
      rw [(sourceHistorySwap_residual H).1, (sourceHistorySwap_selected H).1, ← he]
      exact List.get_mem _ _
    rw [Matrix.updateCol_ne hne]
  rw [heq, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_absorbedPlanarShell_residualDet_moveWhite_le P hc hz j u v S
      A.blackVertex A.whiteVertex t H k x) (norm_nonneg _)

end TiltedIsing.Impl.Reference.Packet7R1
