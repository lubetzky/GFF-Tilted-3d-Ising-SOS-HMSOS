-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletMinor
import TiltedIsing.Impl.RG.TorusFirstStepImageForest

/-! # Slotwise Gram control of marked moving residual minors -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical InnerProductSpace

/-- On the actual moving residual matrix, the marked row and column are
omitted from the Gram budget. Their mass is charged separately to the
nonprincipal covariance image before forest interpolation. The bounds apply on every forest interpolation
parameter (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingResidual_det_of_slotGram
    {H E V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype V] [LinearOrder V]
    {T : RGTorusShape} {n t : V → ℕ} (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    (Z : V → rgPeriodLattice T.basis)
    {q : ℕ} (rows columns : Fin q → Σ v, Fin (n v))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length) (s : S → ℝ) :
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          (b (columns j).1 l + (Z (columns j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) γ
    let residual :=
      fun A => wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) A s h
    ∀ {k : ℕ} (hk : k + 1 = q - S.toList.length),
      let ix := finCongr hk
      let M := (residual (entry 0)).submatrix ix ix
      let N := (residual C).submatrix ix ix
      let tail (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :=
        if γ = 0 then 0 else residual (entry γ) (ix i) (ix j)
      let marked (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :=
        torusFirstStepIntegratedCofactor M N i j * tail i j γ
      ∀ (u v : Fin q → H) (u' v' : Fin q → E) (R B : Fin (k + 1) → ℝ),
      (∀ i j, entry 0 i j = ⟪u i, v j⟫_ℂ) →
      (∀ i j, C i j = ⟪u' i, v' j⟫_ℂ) →
      (∀ i, ‖u (contractionResidualBlack h (ix i))‖ ≤ R i) →
      (∀ j, ‖v (contractionResidualWhite h (ix j))‖ ≤ B j) →
      (∀ i, ‖u' (contractionResidualBlack h (ix i))‖ ≤ R i) →
      (∀ j, ‖v' (contractionResidualWhite h (ix j))‖ ≤ B j) →
      (residual C).det = (residual (entry 0)).det + ∑ j, ∑ i, ∑' γ, marked i j γ ∧
      (∀ i j, Summable (fun γ => ‖marked i j γ‖)) ∧
      ∀ i j, (∑' γ, ‖marked i j γ‖) ≤
        ((∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)) *
          ∑' γ, if γ = 0 then 0 else
            ‖entry γ (contractionResidualBlack h (ix i)) (contractionResidualWhite h (ix j))‖ := by
  intro C entry residual k hk ix M N tail marked u v u' v' R B hM hN hu hv hu' hv'
  let r i := contractionResidualBlack h (ix i)
  let c j := contractionResidualWhite h (ix j)
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let t := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s
  let A (i j : Fin (k + 1)) := (∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)
  have hm : M = Matrix.of (fun i j =>
      ⟪u (r i), v (c j)⟫_ℂ * (forestInterpolation G t (rows (r i)).1 (columns (c j)).1 : ℂ)) := by
    ext i j
    change (forestInterpolation G t (rows (r i)).1 (columns (c j)).1 : ℂ) *
      entry 0 (r i) (c j) = _
    rw [hM, mul_comm]
    rfl
  have hn : N = Matrix.of (fun i j =>
      ⟪u' (r i), v' (c j)⟫_ℂ * (forestInterpolation G t (rows (r i)).1 (columns (c j)).1 : ℂ)) := by
    ext i j
    change (forestInterpolation G t (rows (r i)).1 (columns (c j)).1 : ℂ) *
      C (r i) (c j) = _
    rw [hN, mul_comm]
    rfl
  have hA a (ha : a ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (k + 1)) :
      ‖((M + (a : ℂ) • (N - M)).submatrix i.succAbove j.succAbove).det‖ ≤ A i j := by
    rw [hm, hn]
    exact torusFirstStep_forestCofactor_le_of_slotGram G t
      (fun l => (rows (r l)).1) (fun l => (columns (c l)).1)
      (u ∘ r) (v ∘ c) (u' ∘ r) (v' ∘ c) R B hu hv hu' hv' a ha i j
  let D := ∑ j, ∑ i, A i j
  have hR i : 0 ≤ R i := (norm_nonneg _).trans (hu i)
  have hB j : 0 ≤ B j := (norm_nonneg _).trans (hv j)
  have hA₀ i j : 0 ≤ A i j :=
    mul_nonneg (Finset.prod_nonneg fun l _ => hR _) (Finset.prod_nonneg fun l _ => hB _)
  obtain ⟨hdet, hsum, _⟩ := lastMode_movingResidual_det_of_cofactorBound
    patch K F z y b w hb hw Z rows columns S h s hk D fun a ha i j =>
      (hA a ha i j).trans ((Finset.single_le_sum (fun l _ => hA₀ l j) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun t _ => hA₀ t l)
          (Finset.mem_univ j)))
  refine ⟨hdet, hsum, ?_⟩
  intro i j
  have hcof : ‖torusFirstStepIntegratedCofactor M N i j‖ ≤ A i j := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := A i j)
      (f := fun a => ((M + (a : ℂ) • (N - M)).submatrix i.succAbove j.succAbove).det)
      (fun a ha => by
        have ha' : a ∈ Set.Ioc (0 : ℝ) 1 := by
          simpa only [Set.uIoc_of_le zero_le_one] using ha
        exact hA a ⟨ha'.1.le, ha'.2⟩ i j)
    simpa [torusFirstStepIntegratedCofactor, norm_mul] using hi
  let α : ℂ := forestInterpolation G t (rows (r i)).1 (columns (c j)).1
  obtain ⟨vec, hvec, hunit⟩ := forestInterpolation_exists_complex_unit_gram G t
  have hα : ‖α‖ ≤ 1 := by
    change ‖(forestInterpolation G t (rows (r i)).1 (columns (c j)).1 : ℂ)‖ ≤ 1
    rw [← hvec]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hunit, hunit, one_mul])
  let image (γ : torusFirstStepModePeriodLattice T) :=
    if γ = 0 then 0 else ‖entry γ (r i) (c j)‖
  have ht (γ : torusFirstStepModePeriodLattice T) : ‖tail i j γ‖ = ‖α‖ * image γ := by
    by_cases hγ : γ = 0
    · simp [tail, image, hγ]
    · simp only [tail, image, if_neg hγ, residual, wickResidualMatrix, norm_mul, α, r, c, G, t]
  have hImage : 0 ≤ ∑' γ, image γ := tsum_nonneg fun γ => by
    dsimp only [image]
    split <;> positivity
  change (∑' γ, ‖marked i j γ‖) ≤ A i j * ∑' γ, image γ
  simp only [marked, norm_mul, tsum_mul_left, ht]
  exact mul_le_mul hcof (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hα hImage)
    (mul_nonneg (norm_nonneg _) hImage) (hA₀ i j)

end TiltedIsing.Impl.Transfer
