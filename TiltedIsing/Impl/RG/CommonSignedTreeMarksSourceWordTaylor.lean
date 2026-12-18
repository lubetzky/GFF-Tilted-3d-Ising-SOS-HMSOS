-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceMultiplicity
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement

/-! # Ordered Taylor coefficients of the outer source monomials -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal

/-- The fraction of a monomial coefficient assigned to one ordering of its edges. -/
@[expose] noncomputable def sourceWordFactor {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  (∏ b ∈ (counts e).support, (((counts e b).factorial : ℂ))) / (m.factorial : ℂ)

private theorem counts_perm {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (σ : Equiv.Perm (Fin m)) : counts (e ∘ σ) = counts e :=
  congrArg (fun l : Multiset CoefficientRgEdge => l.toFinsupp)
    (Quot.sound (σ.ofFn_comp_perm e))

private noncomputable def wordProduct {F : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F => ℂ) (e i))

/-- The degree-`m` ordered lift of the monomial coefficients on a finite window. -/
noncomputable def sourceWordsMultilinear {F : Finset CoefficientRgEdge} {m : ℕ}
    (w : FirstBulkSourceMultiIndex → ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ :=
  ∑ e : Fin m → F,
    (w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e)) • wordProduct e

/-- Basis evaluation selects the sole ordered word matching the basis tuple. -/
theorem sourceWordsMultilinear_apply_basis {F : Finset CoefficientRgEdge} {m : ℕ}
    (w : FirstBulkSourceMultiIndex → ℂ) (e : Fin m → F) :
    sourceWordsMultilinear w (fun i => Pi.single (e i) 1) =
      w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e) := by
  classical
  simp only [sourceWordsMultilinear, sum_apply,
    smul_apply, smul_eq_mul, wordProduct,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ h
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ e j := by
      by_contra! he
      exact h (funext he)
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (Pi.single_eq_of_ne hj _), mul_zero]
  · simp

/-- A power series constructed from the ordered lift reads the exact
multinomial share of the underlying monomial on every labelled tuple. -/
theorem sourceTaylorReadout_eq_wordFactor_of_powerSeries
    {F : Finset CoefficientRgEdge} (G : CoefficientRgFiniteSource F → ℂ)
    (w : FirstBulkSourceMultiIndex → ℂ) {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall G (fun _ => sourceWordsMultilinear w) 0 r)
    {m : ℕ} (e : Fin m → F) :
    coefficientRgSourceTaylorReadout G e =
      w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e) := by
  classical
  unfold coefficientRgSourceTaylorReadout
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  have he (σ : Equiv.Perm (Fin m)) :
      sourceWordsMultilinear w (fun i => Pi.single (e (σ i)) 1) =
        w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e) := by
    change sourceWordsMultilinear w (fun i => Pi.single ((e ∘ σ) i) 1) = _
    rw [sourceWordsMultilinear_apply_basis w (e ∘ σ)]
    exact congrArg (fun μ : FirstBulkSourceMultiIndex =>
      w μ * ((∏ b ∈ μ.support, (((μ b).factorial : ℂ))) / (m.factorial : ℂ)))
      (counts_perm (Subtype.val ∘ e) σ)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- The real norm of the ordering factor preserves the multiplicity factorial. -/
theorem norm_sourceWordFactor {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    ‖sourceWordFactor e‖ =
      (∏ b ∈ (counts e).support, (((counts e b).factorial : ℝ))) / (m.factorial : ℝ) := by
  simp [sourceWordFactor]

private theorem wordProduct_norm_le_one {F : Finset CoefficientRgEdge} {m : ℕ}
    (e : Fin m → F) : ‖wordProduct e‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  simp only [wordProduct, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (v i) _)

/-- Evaluation on constant arguments restores the labelled source product. -/
theorem sourceWordsMultilinear_diag {F : Finset CoefficientRgEdge} {m : ℕ}
    (w : FirstBulkSourceMultiIndex → ℂ) (A : CoefficientRgFiniteSource F) :
    (sourceWordsMultilinear w : ContinuousMultilinearMap ℂ
      (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ) (fun _ => A) =
      ∑ e : Fin m → F, (w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e)) *
        ∏ i, A (e i) := by
  classical
  simp only [sourceWordsMultilinear, sum_apply, smul_apply, smul_eq_mul, wordProduct,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]

/-- The ordered coefficients give an absolute operator norm majorant. -/
theorem norm_sourceWordsMultilinear_le {F : Finset CoefficientRgEdge} {m : ℕ}
    (w : FirstBulkSourceMultiIndex → ℂ) :
    ‖(sourceWordsMultilinear w : ContinuousMultilinearMap ℂ
      (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ)‖ ≤
      ∑ e : Fin m → F, ‖w (counts (Subtype.val ∘ e))‖ * ‖sourceWordFactor (Subtype.val ∘ e)‖ := by
  classical
  unfold sourceWordsMultilinear
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [norm_smul, norm_mul]
  exact mul_le_of_le_one_right (by positivity) (wordProduct_norm_le_one e)

end TiltedIsing.Impl.RG.P188
