-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSignedHistory
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Signed differentiation of the actual BBF interpolation integral

The forest and history are held fixed while the covariance is perturbed.
The same interpolation and determinant occur in the positive mark mass.
-/

public section
open Classical Filter MeasureTheory
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

private theorem wickResidual_continuous
    {T V : Type*} [TopologicalSpace T] [Fintype V] [LinearOrder V]
    {q : ℕ} {S : Finset (ForestPair V)} (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (C : T → Matrix (Fin q) (Fin q) ℂ) (t : T → S → ℝ)
    (hC : Continuous C) (ht : Continuous t) :
    Continuous (fun x => wickResidualMatrix S b w (C x) (t x) h) := by
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  apply continuous_matrix
  intro i j
  unfold wickResidualMatrix
  exact (Complex.continuous_ofReal.comp
    ((continuous_forestInterpolation hac _ _).comp
      ((continuous_forestEdgeParameters _ _ S).comp ht))).mul
    ((continuous_apply _).comp ((continuous_apply _).comp hC))

private theorem jetBBFSignedMarks_continuous
    {T : Type*} [TopologicalSpace T] {l r : ℕ}
    (g dg : Fin l → T → ℂ) (M dM : T → Matrix (Fin r) (Fin r) ℂ)
    (hg : ∀ i, Continuous (g i)) (hdg : ∀ i, Continuous (dg i))
    (hM : Continuous M) (hdM : Continuous dM) :
    Continuous (fun x => jetBBFSignedMarks (fun i => g i x) (fun i => dg i x) (M x) (dM x)) := by
  have hline : Continuous (fun x => ∑ e : Fin l,
      ((∏ i ∈ Finset.univ.erase e, g i x) * dg e x) * (M x).det) :=
    continuous_finsetSum _ (fun e _ =>
      ((continuous_finsetProd _ (fun i _ => hg i)).mul (hdg e)).mul hM.matrix_det)
  cases r with
  | zero => exact hline
  | succ r =>
    apply hline.add
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    apply (continuous_finsetProd _ (fun e _ => hg e)).mul
    unfold jetGramEntryMark
    apply (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hdM))).mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    exact (continuous_apply (j.succAbove b)).comp ((continuous_apply (i.succAbove a)).comp hM)

private theorem jetWickHistory_hasDerivAt_signedMarks_at
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (θ : ℝ) :
    let A := C + (θ : ℂ) • dC
    let g := fun i : Fin S.toList.length => A (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    let dg := fun i : Fin S.toList.length => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    HasDerivAt (fun θ : ℝ =>
      contractionCovarianceProduct (C + (θ : ℂ) • dC) h *
        (wickResidualMatrix S b w (C + (θ : ℂ) • dC) t h).det)
      (jetBBFSignedMarks g dg (wickResidualMatrix S b w A t h)
        (wickResidualMatrix S b w dC t h)) θ := by
  dsimp only
  let A := C + (θ : ℂ) • dC
  have hi : HasDerivAt (fun u : ℝ => u - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h0 := jetWickHistory_hasDerivAt_signedMarks S b w A dC t h
  have hh := h0.scomp_of_eq θ hi (sub_self θ).symm
  have he (u : ℝ) : A + ((u - θ : ℝ) : ℂ) • dC = C + (u : ℂ) • dC := by
    rw [Complex.ofReal_sub, sub_smul]
    unfold A
    abel
  have hf : ((fun u : ℝ => contractionCovarianceProduct (A + (u : ℂ) • dC) h *
      (wickResidualMatrix S b w (A + (u : ℂ) • dC) t h).det) ∘ fun u : ℝ => u - θ) =
      (fun u : ℝ => contractionCovarianceProduct (C + (u : ℂ) • dC) h *
        (wickResidualMatrix S b w (C + (u : ℂ) • dC) t h).det) := by
    funext u
    rw [Function.comp_apply, he u]
  rw [← hf]
  simpa only [one_smul, A] using hh

/-- Differentiation commutes with the actual compact interpolation
integral for one compatible forest history. The integrand of the
derivative consists of its original line and entry marks, with their
signs and interpolation factors. -/
theorem jetWickHistoryIntegral_hasDerivAt_signedMarks
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (C dC : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    let U := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let g := fun i : Fin S.toList.length => C (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    let dg := fun i : Fin S.toList.length => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i)
    HasDerivAt (fun θ : ℝ => ∫ t in U,
      contractionCovarianceProduct (C + (θ : ℂ) • dC) h *
        (wickResidualMatrix S b w (C + (θ : ℂ) • dC) t h).det)
      (∫ t in U, jetBBFSignedMarks g dg (wickResidualMatrix S b w C t h)
        (wickResidualMatrix S b w dC t h)) 0 := by
  dsimp only
  let U := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let A (θ : ℝ) := C + (θ : ℂ) • dC
  let F (θ : ℝ) (t : S → ℝ) :=
    contractionCovarianceProduct (A θ) h * (wickResidualMatrix S b w (A θ) t h).det
  let G (θ : ℝ) (t : S → ℝ) :=
    jetBBFSignedMarks
      (fun i => A θ (jetKernelOneStepHistoryBlackEmbedding h i)
        (jetKernelOneStepHistoryWhiteEmbedding h i))
      (fun i => dC (jetKernelOneStepHistoryBlackEmbedding h i)
        (jetKernelOneStepHistoryWhiteEmbedding h i))
      (wickResidualMatrix S b w (A θ) t h) (wickResidualMatrix S b w dC t h)
  have hA : Continuous A := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hF (θ : ℝ) : Continuous (F θ) :=
    continuous_const.mul (wickResidual_continuous hS b w h _ _ continuous_const continuous_id).matrix_det
  have hG : Continuous (fun z : ℝ × (S → ℝ) => G z.1 z.2) := by
    apply jetBBFSignedMarks_continuous
    · intro i
      exact (continuous_apply _).comp ((continuous_apply _).comp (hA.comp continuous_fst))
    · intro i
      exact continuous_const
    · exact wickResidual_continuous hS b w h _ _ (hA.comp continuous_fst) continuous_snd
    · exact wickResidual_continuous hS b w h _ _ continuous_const continuous_snd
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := fun _ : S => (0 : ℝ))
    (b := fun _ => 1))).exists_bound_of_continuousOn hG.continuousOn
  have hU : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmem : ∀ᵐ t ∂((volume : Measure (S → ℝ)).restrict U), t ∈ U :=
    ae_restrict_mem measurableSet_Icc
  have hdom : ∀ᵐ t ∂((volume : Measure (S → ℝ)).restrict U),
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖G x t‖ ≤ B :=
    hmem.mono (fun t ht x hx => hB (x,t) ⟨hx, ht⟩)
  have hdiff : ∀ᵐ t ∂((volume : Measure (S → ℝ)).restrict U),
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun θ => F θ t) (G x t) x :=
    Eventually.of_forall (fun t x _ => jetWickHistory_hasDerivAt_signedMarks_at S b w C dC t h x)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall fun θ => (hF θ).aestronglyMeasurable)
    (hF 0).integrableOn_Icc
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    hdom (continuous_const.integrableOn_Icc (a := fun _ : S => (0 : ℝ)) (b := fun _ => 1)) hdiff
  simpa only [F, G, A, Complex.ofReal_zero, zero_smul, add_zero] using hderiv

/-- The unintegrated signed line and minor marks for one compatible
history, using the same slots as its positive mark mass. -/
@[expose] noncomputable def jetWickHistorySignedMarks
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) : ℂ :=
  jetBBFSignedMarks
    (fun i => C (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (fun i => dC (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i))
    (wickResidualMatrix S b w C t h) (wickResidualMatrix S b w dC t h)

/-- The positive sum counts exactly the marks used in the signed
interpolation derivative. -/
theorem jetWickHistorySignedMarks_norm_le
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    ‖jetWickHistorySignedMarks S b w C dC t h‖ ≤ jetWickHistoryAbsoluteMarks S b w C dC t h :=
  jetBBFSignedMarks_norm_le _ _ _ _

/-- The derivative of the actual connected moment is the sum of
signed one-mark integrals over all compatible histories. Both the
unmarked forest identity and its derivative use the same covariance. -/
theorem jetWickConnectedMoment_hasDerivAt_signedMarks
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C dC : Matrix (Fin q) (Fin q) ℂ) :
    HasDerivAt (fun θ : ℝ => gaussianReplicaConnectedMoment b w (C + (θ : ℂ) • dC))
      (∑ S ∈ wickSpanningTrees (V := V), ∑ h ∈ compatibleContractionHistories S.toList b w,
        (contractionHistorySign h : ℂ) * ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          jetWickHistorySignedMarks S b w C dC t h) 0 := by
  simp_rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
  apply HasDerivAt.fun_sum
  intro S hS
  apply HasDerivAt.fun_sum
  intro h _
  have hd := (jetWickHistoryIntegral_hasDerivAt_signedMarks S hS b w C dC h).const_mul
    (contractionHistorySign h : ℂ)
  simpa only [jetWickHistorySignedMarks, integral_const_mul, mul_assoc] using hd

end TiltedIsing.Impl.RG
