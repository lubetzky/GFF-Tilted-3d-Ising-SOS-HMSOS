-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksIntegratedDerivative
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Individual marks of an actual interpolated Wick history

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Tree-line choices use the original occurrence labels
of the compatible history. Residual entries retain the actual
minimum-path covariance and their signed cofactors.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct ENNReal
namespace TiltedIsing.Impl.RG

/-- Positive mass of each separate line or cofactor contribution.
An empty residual matrix contributes its unit determinant to line
marks, with an empty sum of entry marks. -/
@[expose] noncomputable def jetBBFAbsoluteMarks {l : ℕ}
    (g dg : Fin l → ℂ) : {r : ℕ} →
      Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ → ℝ
  | 0, M, _ =>
    ∑ e, ‖((∏ f ∈ Finset.univ.erase e, g f) * dg e) * M.det‖
  | _ + 1, M, dM =>
    (∑ e, ‖((∏ f ∈ Finset.univ.erase e, g f) * dg e) * M.det‖) +
      ∑ j, ∑ i, ‖(∏ e, g e) * jetGramEntryMark M dM i j‖

private theorem jetBBFAbsoluteMarks_le
    {l r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g dg : Fin l → ℂ) (w : Fin l → ℝ) (A B : Fin r → H)
    (dM : Matrix (Fin r) (Fin r) ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hg : ∀ i, ‖g i‖ ≤ w i) (hdg : ∀ i, ‖dg i‖ ≤ d * w i)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hM : ∀ i j, ‖dM i j‖ ≤ d) {N : ℕ} (hN : l + r ≤ N) :
    (4 / 5 : ℝ)^N * jetBBFAbsoluteMarks g dg
      (Matrix.of fun i j => ⟪A i, B j⟫_ℂ) dM ≤ 250 * d * ∏ i, w i := by
  cases r with
  | zero =>
    simpa [jetBBFAbsoluteMarks, Matrix.det_fin_zero] using
      jetBBFLineMarks_degreeReserve_le g dg w d hd hg hdg (by omega : l ≤ N)
  | succ r =>
    have hh := jetBBFIntegrand_marked_sum_norm_le Finset.univ g dg w A B dM
      (show (0 : ℝ) ≤ 1 by norm_num) hd (fun i _ => hg i) (fun i _ => hdg i)
      hA hB (fun i j => by simpa using hM i j)
    change (4 / 5 : ℝ)^N * (_ + _) ≤ _
    have heq : (fun a b : Fin l => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin l)) := Subsingleton.elim _ _
    dsimp only at hh
    rw [heq] at hh
    simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at hh
    have hw : 0 ≤ ∏ i, w i := Finset.prod_nonneg (fun i _ => (norm_nonneg _).trans (hg i))
    calc
      _ ≤ (4 / 5 : ℝ)^N * (d * ((l : ℝ) + ((r + 1 : ℕ) : ℝ)^2) * ∏ i, w i) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (d * ∏ i, w i) * (((l : ℝ) + ((r + 1 : ℕ) : ℝ)^2) * (4 / 5 : ℝ)^N) := by ring
      _ ≤ (d * ∏ i, w i) * 250 :=
        mul_le_mul_of_nonneg_left (jetPropagatorMark_degreeReserve N l (r+1) hN)
          (mul_nonneg hd hw)
      _ = _ := by ring

/-- The positive mass of a single actual history, before forest
integration. Both covariances have dimensionless Gram normalization. -/
@[expose] noncomputable def jetWickHistoryAbsoluteMarks
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) : ℝ :=
  jetBBFAbsoluteMarks
    (fun i => C (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (fun i => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (wickResidualMatrix S b w C t h) (wickResidualMatrix S b w dC t h)

/-- The degree reserve pays for all individual marks at each actual forest
point. A common line envelope bounds the ordinary and differentiated
line independently, including where the ordinary covariance vanishes. -/
theorem jetWickHistoryAbsoluteMarks_degree_le
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC E : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (A B : Fin q → H) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ i j, C i j = ⟪A i, B j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hE : ∀ i j, ‖C i j‖ ≤ ‖E i j‖)
    (hdE : ∀ i j, ‖dC i j‖ ≤ d * ‖E i j‖)
    (hdC : ∀ i j, ‖dC i j‖ ≤ d) {N : ℕ} (hN : q ≤ N) :
    (4 / 5 : ℝ)^N * jetWickHistoryAbsoluteMarks S b w C dC t h ≤
      250 * d * ‖contractionCovarianceProduct E h‖ := by
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let u := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S t
  obtain ⟨v, hv, hnorm⟩ := forestInterpolation_tensor_gram (H := H) G u
  let L := fun i => A (contractionResidualBlack h i) ⊗ₜ[ℂ] v (b (contractionResidualBlack h i))
  let R := fun j => B (contractionResidualWhite h j) ⊗ₜ[ℂ] v (w (contractionResidualWhite h j))
  have hm : wickResidualMatrix S b w C t h = Matrix.of (fun i j => ⟪L i, R j⟫_ℂ) := by
    ext i j
    change _ = inner ℂ (L i) (R j)
    rw [wickResidualMatrix]
    dsimp only [L, R, Matrix.of_apply]
    rw [hv, hC]
    exact mul_comm _ _
  obtain ⟨a, ha, haNorm⟩ := forestInterpolation_exists_complex_unit_gram G u
  have hdm (i j) : ‖wickResidualMatrix S b w dC t h i j‖ ≤ d := by
    simp only [wickResidualMatrix, norm_mul]
    rw [← ha]
    apply (mul_le_mul (norm_inner_le_norm _ _) (hdC _ _) (norm_nonneg _) (by positivity)).trans
    simp only [haNorm, one_mul, le_refl]
  rw [jetWickHistoryAbsoluteMarks, hm, jetKernelOneStep_history_covariance_prod, norm_prod]
  exact jetBBFAbsoluteMarks_le _ _ _ L R _ d hd (fun _ => hE _ _) (fun _ => hdE _ _)
    (fun i => (hnorm _ _).trans_le (hA _)) (fun j => (hnorm _ _).trans_le (hB _))
    hdm (by have := contractionHistory_le h; omega)

/-- Forest integration on the actual interpolation cube preserves the
positive bound because its volume is one. -/
theorem jetWickHistoryAbsoluteMarks_integral_le
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC E : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length)
    (A B : Fin q → H) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ i j, C i j = ⟪A i, B j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hE : ∀ i j, ‖C i j‖ ≤ ‖E i j‖)
    (hdE : ∀ i j, ‖dC i j‖ ≤ d * ‖E i j‖)
    (hdC : ∀ i j, ‖dC i j‖ ≤ d) {N : ℕ} (hN : q ≤ N) :
    (∫⁻ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      ENNReal.ofReal ((4 / 5 : ℝ)^N * jetWickHistoryAbsoluteMarks S b w C dC t h)) ≤
      ENNReal.ofReal (250 * d * ‖contractionCovarianceProduct E h‖) := by
  calc
    _ ≤ ∫⁻ _ in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        ENNReal.ofReal (250 * d * ‖contractionCovarianceProduct E h‖) :=
      lintegral_mono fun t => ENNReal.ofReal_le_ofReal
        (jetWickHistoryAbsoluteMarks_degree_le S b w C dC E t h A B d hd
          hC hA hB hE hdE hdC hN)
    _ = _ := by simp [Real.volume_Icc_pi]

end TiltedIsing.Impl.RG
