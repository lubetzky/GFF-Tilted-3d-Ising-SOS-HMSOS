-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellFiniteSize
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftDeterminant
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import TiltedIsing.Impl.RG.TorusFirstStepImageForest

/-! # Selected scale-one jet lines in parent-edge order

Reindex the actual BBF contractions by child vertex, keeping the direction
and the chirality test on every selected line. This is the tree-product
part of the finite-size comparison in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] and
GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- A Taylor generator viewed in the units of the shell being integrated. -/
@[expose] noncomputable def scaleOneTaylorLiftSite {N : ℕ} (L : ℝ) (k : ℕ)
    (a : TaylorJetSite N) : TaylorLiftSite :=
  ⟨a.1.2, a.2, (((2 : ℝ)^k)⁻¹ : ℝ) • samplePoint L N a.1.1⟩

/-- The matrix of normalized Taylor covariances is the scale-one lifted
matrix with the common Gram normalization restored. -/
theorem normalizedTaylorJetCov_submatrix_eq_scaleOneLift
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) {q : ℕ}
    (row col : Fin q → TaylorJetSite N) :
    (P.normalizedTaylorJetCov c0 L N k z).submatrix
        (taylorJetEquiv N ∘ row) (taylorJetEquiv N ∘ col) =
      (((taylorLiftGramBound P c0)^2 : ℝ) : ℂ) •
        taylorLiftMatrix P c0 z (Matrix.of fun _ _ => 1)
          (scaleOneTaylorLiftSite L k ∘ row) (scaleOneTaylorLiftSite L k ∘ col)
          (torusProbeKernel c0 (L / 2^k)) := by
  ext i j
  have hg : (taylorLiftGramBound P c0)^2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
  rw [Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
    P.normalizedTaylorJetCov_eq_scaleOne c0 hc hL hN k z, Matrix.smul_apply]
  simp only [taylorLiftMatrix, Matrix.of_apply, Function.comp_apply, scaleOneTaylorLiftSite,
    mul_one, smul_eq_mul, ← smul_sub, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hg, Complex.ofReal_one, one_mul]

/-- The black and white occurrences selected for a child are owned by
the two endpoints of its parent edge, in one of the two orientations. -/
theorem taylorSelectedLine_owner {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (b w : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
    (hh : ContractionHistoryCompatible T.val.toList b w h) (j : Fin r) :
    let l := firstTreeChildLineEquiv T.val T.property j
    let i := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)
    let i' := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l)
    (b i = j.succ ∧ w i' = firstTreeLabelledParent T j) ∨
      (b i = firstTreeLabelledParent T j ∧ w i' = j.succ) := by
  intro l i i'
  have hends := contractionHistoryCompatible_get T.val.toList b w h hh l
  have hline := firstTreeChildLine_spec T.val T.property j
  rw [← firstTreeChildLineEquiv_apply] at hline
  exact Sym2.eq_iff.mp (hends.trans hline)

/-- Reindex the actual selected covariance product by child vertex.
The displacement retains the original black-to-white orientation.
Cross-chirality choices vanish as in the covariance. -/
theorem taylorSelectedCovarianceProduct_eq_scaleOne
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (h : ContractionHistory q T.val.toList.length)
    (row col : Fin q → TaylorJetSite N) :
    let C := (P.normalizedTaylorJetCov c0 L N k z).submatrix
      (taylorJetEquiv N ∘ row) (taylorJetEquiv N ∘ col)
    let e := firstTreeChildLineEquiv T.val T.property
    let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
    let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
    let x j := scaleOneTaylorLiftSite L k (row (i j))
    let y j := scaleOneTaylorLiftSite L k (col (i' j))
    contractionCovarianceProduct C h =
      ∏ j : Fin r, if (x j).chirality = (y j).chirality then
        torusProbeKernel c0 (L / 2^k)
          (P.taylorShellSymbol c0 z (x j).chirality (x j).order (y j).order)
          ((y j).position - (x j).position)
      else 0 := by
  classical
  intro C e i i' x y
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, ← e.prod_comp]
  apply Finset.prod_congr rfl
  intro j _
  change C (i j) (i' j) = _
  rw [show C (i j) (i' j) = P.normalizedTaylorJetCov c0 L N k z
    (taylorJetEquiv N (row (i j))) (taylorJetEquiv N (col (i' j))) from rfl,
    P.normalizedTaylorJetCov_eq_scaleOne c0 hc hL hN k z]
  simp only [x, y, scaleOneTaylorLiftSite, ← smul_sub]

/-- The homogeneous positive line envelope for the finite-size defect. -/
@[expose] noncomputable def taylorDefectLine (C b ℓ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  C * Real.exp (-b * Real.sqrt (dist (taylorTorusPoint ℓ x) (taylorTorusPoint ℓ y)))

/-- The defect line mass is symmetric, independently of fermion order. -/
theorem taylorDefectLine_comm (C b ℓ : ℝ) (x y : ℝ × ℝ) :
    taylorDefectLine C b ℓ x y = taylorDefectLine C b ℓ y x := by
  exact congrArg (fun d => C * Real.exp (-b * Real.sqrt d)) (dist_comm _ _)

/-- The defect envelope's selected-line product is the norm of the
covariance product for the corresponding positive matrix. This gives
the matrix to use in the compatible-history summation. -/
theorem taylorDefectLine_product_eq_history_norm {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (h : ContractionHistory q T.val.toList.length) (C b ℓ : ℝ)
    (hC : 0 ≤ C) (hℓ : 0 < ℓ) (x y : Fin q → ℝ × ℝ)
    (flip : Fin r → Bool) :
    let e := firstTreeChildLineEquiv T.val T.property
    let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
    let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
    let d j := if flip j then x (i j) - y (i' j) else y (i' j) - x (i j)
    (∏ j : Fin r, C * Real.exp (-b * Real.sqrt ‖nearestTaylorDisplacement ℓ (d j)‖)) =
      ‖contractionCovarianceProduct (Matrix.of fun i j =>
         (taylorDefectLine C b ℓ (x i) (y j) : ℂ)) h‖ := by
  intro e i i' d
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod, ← e.prod_comp]
  apply Finset.prod_congr rfl
  intro j _
  change _ = ‖(taylorDefectLine C b ℓ (x (i j)) (y (i' j)) : ℂ)‖
  rw [Complex.norm_real, taylorDefectLine, Real.norm_of_nonneg
    (mul_nonneg hC (Real.exp_nonneg _)), norm_nearestTaylorDisplacement hℓ]
  cases hj : flip j
  · rw [show d j = y (i' j) - x (i j) by simp [d, hj], dist_taylorTorusPoint hℓ]
  · rw [show d j = x (i j) - y (i' j) by simp [d, hj],
      dist_comm (taylorTorusPoint ℓ (x (i j))), dist_taylorTorusPoint hℓ]

end TiltedIsing.Impl.Reference.GMT20Parameters
