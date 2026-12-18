-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickHistory
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # The signed derivative of one actual BBF history

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A real parameter in the complex propagator pencil
suffices to identify its first variation. The history sign can
multiply both sides unchanged.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Signed sum of the same individual terms counted by
`jetBBFAbsoluteMarks`. -/
@[expose] noncomputable def jetBBFSignedMarks {l : ℕ}
    (g dg : Fin l → ℂ) : {r : ℕ} →
      Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ → ℂ
  | 0, M, _ =>
    ∑ e, ((∏ f ∈ Finset.univ.erase e, g f) * dg e) * M.det
  | _ + 1, M, dM =>
    (∑ e, ((∏ f ∈ Finset.univ.erase e, g f) * dg e) * M.det) +
      ∑ j, ∑ i, (∏ e, g e) * jetGramEntryMark M dM i j

/-- The positive BBF mass dominates the signed derivative before the
interpolation or spatial integrals. -/
theorem jetBBFSignedMarks_norm_le {l r : ℕ} (g dg : Fin l → ℂ)
    (M dM : Matrix (Fin r) (Fin r) ℂ) :
    ‖jetBBFSignedMarks g dg M dM‖ ≤ jetBBFAbsoluteMarks g dg M dM := by
  cases r with
  | zero =>
    exact norm_sum_le _ _
  | succ r =>
    apply (norm_add_le _ _).trans
    exact add_le_add (norm_sum_le _ _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))

private theorem jetBBF_hasDerivAt_signed_marks {l r : ℕ}
    (g : Fin l → ℝ → ℂ) (dg : Fin l → ℂ)
    (M : ℝ → Matrix (Fin r) (Fin r) ℂ) (dM : Matrix (Fin r) (Fin r) ℂ) (θ : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (dg i) θ)
    (hM : ∀ i j, HasDerivAt (fun z => M z i j) (dM i j) θ) :
    HasDerivAt (fun θ => (∏ i, g i θ) * (M θ).det)
      (jetBBFSignedMarks (fun i => g i θ) dg (M θ) dM) θ := by
  have hEq : (fun a b : Fin l => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin l)) := Subsingleton.elim _ _
  cases r with
  | zero =>
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hg i)
    simpa only [jetBBFSignedMarks, Matrix.det_fin_zero, mul_one, smul_eq_mul] using hp
  | succ r =>
    have hp := jetBBFIntegrand_hasDerivAt Finset.univ g dg M dM θ (fun i _ => hg i) hM
    rw [hEq] at hp
    exact hp

/-- Differentiating one actual compatible history inserts exactly one
tree line or residual matrix entry. The residual entries use the same
minimum-path interpolation factors as the original matrix. -/
theorem jetWickHistory_hasDerivAt_signedMarks
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    let g := fun i : Fin S.toList.length => C (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    let dg := fun i : Fin S.toList.length => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    HasDerivAt (fun θ : ℝ =>
      contractionCovarianceProduct (C + (θ : ℂ) • dC) h *
        (wickResidualMatrix S b w (C + (θ : ℂ) • dC) t h).det)
      (jetBBFSignedMarks g dg (wickResidualMatrix S b w C t h)
        (wickResidualMatrix S b w dC t h)) 0 := by
  dsimp only
  have haff (u du : ℂ) : HasDerivAt (fun θ : ℝ => u + (θ : ℂ) * du) du 0 := by
    simpa only [Complex.ofReal_one, one_mul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const du).const_add u
  let P (θ : ℝ) := C + (θ : ℂ) • dC
  have hp := jetBBF_hasDerivAt_signed_marks
    (fun i θ => P θ (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (fun i => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (fun θ => wickResidualMatrix S b w (P θ) t h) (wickResidualMatrix S b w dC t h) 0
    (fun _ => haff _ _) (by
      intro i j
      unfold wickResidualMatrix
      convert (haff (C (contractionResidualBlack h i) (contractionResidualWhite h j))
        (dC (contractionResidualBlack h i) (contractionResidualWhite h j))).const_mul _ using 1
      rfl)
  simpa only [← jetKernelOneStep_history_covariance_prod, P, Complex.ofReal_zero, zero_smul,
    add_zero] using hp

end TiltedIsing.Impl.RG
