-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSlotGram
import Mathlib.Tactic

/-! # Integrated winding contribution of a moving ultraviolet forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory
open scoped Classical InnerProductSpace

/-- Multiply the integrated residual difference by the principal tree lines
of the very same contraction history. The nonprincipal image mass is paid
only in the marked column. The surviving Gram slots keep their individual
budgets, and the tree and pattern weights from the winding estimate can be
passed to the rooted activity sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingForest_residualIntegral_le_of_slotGram
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    (Z : Fin (m + 1) → rgPeriodLattice T.basis)
    {q k : ℕ} (rows columns : Fin q → Σ v, Fin (n v))
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (hk : k + 1 = q - S.toList.length) :
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          (b (columns j).1 l + (Z (columns j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) γ
    let r i := contractionResidualBlack h (finCongr hk i)
    let c j := contractionResidualWhite h (finCongr hk j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let det A := ∫ s in cube,
      (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) A s h).det
    let line i := entry 0
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    ∀ (u v : Fin q → H) (u' v' : Fin q → E) (R B : Fin (k + 1) → ℝ)
      (rate : ℝ) (size : Fin (m + 1) → ℝ) (weight : Fin S.toList.length → ℝ),
      (∀ i j, entry 0 i j = ⟪u i, v j⟫_ℂ) →
      (∀ i j, C i j = ⟪u' i, v' j⟫_ℂ) →
      (∀ i, ‖u (r i)‖ ≤ R i) →
      (∀ j, ‖v (c j)‖ ≤ B j) →
      (∀ i, ‖u' (r i)‖ ≤ R i) →
      (∀ j, ‖v' (c j)‖ ≤ B j) →
      (∀ i j, (∑' γ, if γ = 0 then 0 else ‖entry γ (r i) (c j)‖) ≤
        rate * (∏ v, size v) * ∏ l, weight l) →
      ‖(∏ i, line i) * (det C - det (entry 0))‖ ≤
        (rate * (∏ v, size v)) * (∏ i, weight i * ‖line i‖) *
          ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), ((∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)) := by
  intro C entry r c cube det line u v u' v' R B rate size weight hM hN hu hv hu' hv' htail
  let A (i j : Fin (k + 1)) := (∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)
  let W := rate * (∏ v, size v) * ∏ l, weight l
  have hA i j : 0 ≤ A i j := mul_nonneg
    (Finset.prod_nonneg fun l _ => (norm_nonneg _).trans (hu (i.succAbove l)))
    (Finset.prod_nonneg fun l _ => (norm_nonneg _).trans (hv (j.succAbove l)))
  let Rmat (X : Matrix (Fin q) (Fin q) ℂ) s :=
    wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) X s h
  have hpoint (s : S → ℝ) : ‖(Rmat C s).det - (Rmat (entry 0) s).det‖ ≤
      W * ∑ j, ∑ i, A i j := by
    obtain ⟨he, hs, hm⟩ := lastMode_movingResidual_det_of_slotGram
      patch K F z y b w hb hw Z rows columns S h s hk u v u' v' R B
      hM hN hu hv hu' hv'
    let ix := finCongr hk
    let mark (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :=
      torusFirstStepIntegratedCofactor ((Rmat (entry 0) s).submatrix ix ix)
        ((Rmat C s).submatrix ix ix) i j *
        (if γ = 0 then 0 else Rmat (entry γ) s (ix i) (ix j))
    change (Rmat C s).det = (Rmat (entry 0) s).det + ∑ j, ∑ i, ∑' γ, mark i j γ at he
    rw [he, add_sub_cancel_left, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_tsum_le_tsum_norm (hs i j)).trans ((hm i j).trans
      (by rw [mul_comm W]; exact mul_le_mul_of_nonneg_left (htail i j) (hA i j)))
  let μ := volume.restrict cube
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, cube, Real.volume_Icc_pi]⟩
  have hint (X : Matrix (Fin q) (Fin q) ℂ) : IntegrableOn (fun s => (Rmat X s).det) cube := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc)
    apply Continuous.continuousOn
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun s => (forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair _ => e.1.1) (fun e => e.1.2) S)
      (forestEdgeParameters (fun e : ForestPair _ => e.1.1) (fun e => e.1.2) S s)
      (rows (contractionResidualBlack h i)).1 (columns (contractionResidualWhite h j)).1 : ℂ) *
      X (contractionResidualBlack h i) (contractionResidualWhite h j))
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp (continuous_forestEdgeParameters _ _ S))).mul
      continuous_const
  have hdet : ‖det C - det (entry 0)‖ ≤ W * ∑ j, ∑ i, A i j := by
    change ‖(∫ s, (Rmat C s).det ∂μ) - (∫ s, (Rmat (entry 0) s).det ∂μ)‖ ≤ _
    rw [← integral_sub (hint C) (hint (entry 0))]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hpoint))
  rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_left hdet (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
    (by dsimp only [W, A]; ring)

end TiltedIsing.Impl.Transfer
