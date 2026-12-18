-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
public import TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import all TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Smooth tests for the finite ordinary Taylor subtraction -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite retained-coordinate test is a finite sum of characters.
Its first derivative has a global finite bound, uniformly over the
positions of the tested tuple. -/
theorem nativeJetRead_contDiff_derivBound
    {n m : ℕ} (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) :
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      read (ExteriorAlgebra.ιMulti ℂ n (fun i =>
        nativeOrdinaryOccurrenceJet c L T a (β i) (dirs i) (y (.inl i))))
    ContDiff ℝ 1 F ∧ ∃ K : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ K := by
  classical
  intro F
  let Y := (Fin n ⊕ Fin m) → ℝ × ℝ
  let J := Fin n → IRPair c L
  let Z (i : Fin n) (k : IRPair c L) : Gen (irDim c L) :=
    (if decide (k.2 = 1) = (β i).1 then ((T : ℂ)^2)⁻¹ * ((dirs i).map (fun v =>
        referenceDensityTorusRawFourierPhase T k.1.val (if (β i).2 then v else -v))).prod else 0) •
      ((if (β i).2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L k) (!(β i).2)) 1)
  let A (j : J) := read (ExteriorAlgebra.ιMulti ℂ n (fun i => Z i (j i)))
  let M (j : J) : Y →L[ℝ] ℂ := ∑ i : Fin n,
    (retainedPhaseCLM T (j i).1.val (β i).2).comp (ContinuousLinearMap.proj (Sum.inl i))
  let V (y : Y) (i : Fin n) (k : IRPair c L) :=
    Complex.exp (retainedPhaseCLM T k.1.val (β i).2 (y (.inl i))) • Z i k
  have hV (y : Y) (i : Fin n) :
      nativeOrdinaryOccurrenceJet c L T a (β i) (dirs i) (y (.inl i)) = ∑ k, V y i k := by
    unfold nativeOrdinaryOccurrenceJet
    apply Finset.sum_congr rfl
    intro k _
    simp only [V, Z, retainedPhaseCLM_apply, smul_smul]
    split_ifs <;> simp [mul_comm] <;> ring
  let p : MultilinearMap ℂ (fun _ : Fin n => Gen (irDim c L)) ℂ :=
    read.compMultilinearMap (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap
  have hF : F = fun y => ∑ j : J, A j * Complex.exp (M j y) := by
    funext y
    change p (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (dirs i) (y (.inl i))) = _
    simp_rw [hV]
    rw [p.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [V, p.map_smul_univ, smul_eq_mul, ← Complex.exp_sum, M,
      sum_apply, ContinuousLinearMap.comp_apply]
    exact mul_comm _ _
  rw [hF]
  have hdiff (j : J) : ContDiff ℝ 1 (fun y => A j * Complex.exp (M j y)) :=
    contDiff_const.mul (M j).contDiff.cexp
  refine ⟨ContDiff.sum (fun j _ => hdiff j), ?_⟩
  refine ⟨∑ j : J, ‖A j‖ * ‖M j‖, fun y => ?_⟩
  have hd (j : J) : HasFDerivAt (fun z : Y => A j * Complex.exp (M j z))
      ((A j * Complex.exp (M j y)) • M j) y := by
    simpa only [smul_smul] using (M j).hasFDerivAt.cexp.const_mul (A j)
  rw [(HasFDerivAt.fun_sum (fun j _ => hd j)).fderiv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hM : (M j y).re = 0 := by
    simp only [M, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.re_sum, retainedPhaseCLM_apply,
      referenceDensityTorusRawFourierPhase, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero,
      sub_zero, Finset.sum_const_zero]
  rw [norm_smul, norm_mul, Complex.norm_exp, hM, Real.exp_zero, mul_one]

/-- The finite retained-coordinate test is a finite sum of characters.
Its first derivative has a global finite bound, uniformly over the
positions of the tested tuple. -/
theorem nativeOrdinaryJetRead_contDiff_derivBound
    {n : ℕ} (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) :
    let F (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) :=
      read (ExteriorAlgebra.ιMulti ℂ n (fun i =>
        nativeOrdinaryOccurrenceJet c L T a (β i) (dirs i) (y (.inl i))))
    ContDiff ℝ 1 F ∧ ∃ K : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ K :=
  nativeJetRead_contDiff_derivBound c L T a read β dirs

/-- The same smooth test estimate for an unlabelled retained word. -/
theorem nativeOrdinaryRetainedRead_contDiff_derivBound
    {n : ℕ} (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin n → Bool × Bool) :
    let F (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) :=
      nativeCenteredRetainedRead c L T a read n β (y ∘ Sum.inl)
    ContDiff ℝ 1 F ∧ ∃ K : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ K := by
  simpa only [nativeOrdinaryOccurrenceJet_nil, nativeCenteredRetainedRead, Function.comp_apply]
    using nativeOrdinaryJetRead_contDiff_derivBound c L T a read β (fun _ => [])

end TiltedIsing.Impl.Reference.Packet7R1
