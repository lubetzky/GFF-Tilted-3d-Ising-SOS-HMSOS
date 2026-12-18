-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingMeasures
import TiltedIsing.Impl.RG.MovingFirstIntegrationTermContinuity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-! # Control of moving incoming ratios in the auxiliary kinetic read -/

public section

open scoped BigOperators TensorProduct ENNReal Topology
open Classical MeasureTheory Filter Set Metric

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Grassmann Dimers Reference Packet7R1 GMT20Parameters TwoBlock

private theorem covarianceFunctional_differentiableAt
    {z : ℂ} {n : ℕ}
    (C : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, DifferentiableAt ℂ (fun y => C y i j) z) (F : Algebra n) :
    DifferentiableAt ℂ (fun y => gaussianCovarianceFunctional (C y) F) z := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    exact Submodule.mem_top
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨r,s,b,w⟩,rfl⟩ := h
    by_cases hrs : r = s
    · subst s
      simp only [gaussianCovarianceFunctional_colourWord]
      exact (differentiableAt_const _).mul (by
        simp only [Matrix.det_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
        exact DifferentiableAt.fun_sum fun σ _ => (DifferentiableAt.fun_finsetProd fun i _ =>
          hC (b (σ i)) (w i)).const_mul _)
    · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ hrs]
      exact differentiableAt_const _
  | zero => simp only [map_zero]; exact differentiableAt_const _
  | add _ _ _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul c _ _ h =>
    simp only [map_smul, smul_eq_mul]
    exact h.const_mul _

private theorem externalCovarianceFunctional_coordinate_differentiableAt
    {z : ℂ} {n d : ℕ}
    (C : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, DifferentiableAt ℂ (fun y => C y i j) z)
    (L : Algebra d →ₗ[ℂ] ℂ) (F : GaussianExternalAlgebra n d) :
    DifferentiableAt ℂ (fun y => L (externalCovarianceFunctional (C y) F)) z := by
  let E := GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
    (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace d))
  let e := E.symm.toLinearMap.comp
    (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n) (GeneratorSpace d)).toLinearMap
  change DifferentiableAt ℂ (fun y => L ((TensorProduct.lid ℂ (Algebra d))
    (TensorProduct.map (gaussianCovarianceFunctional (C y)) LinearMap.id (e F)))) z
  generalize e F = Z
  induction Z using TensorProduct.inductionOn with
  | tmul f a =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      map_smul, smul_eq_mul]
    exact (covarianceFunctional_differentiableAt C hC f).mul_const _
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂

private theorem coordinates_mul_differentiableAt
    {B I : Type*} {z : ℂ} [Fintype I] [Ring B] [Algebra ℂ B]
    (b : Module.Basis I ℂ B) {f g : ℂ → B}
    (hf : ∀ i, DifferentiableAt ℂ (fun y => b.repr (f y) i) z)
    (hg : ∀ i, DifferentiableAt ℂ (fun y => b.repr (g y) i) z) (i : I) :
    DifferentiableAt ℂ (fun y => b.repr (f y * g y) i) z := by
  simp_rw [← b.coord_apply] at hf hg ⊢
  have he (y : ℂ) : b.coord i (f y * g y) =
      ∑ j, ∑ k, b.coord j (f y) * b.coord k (g y) * b.coord i (b j * b k) := by
    conv_lhs =>
      rw [← b.sum_repr (f y), ← b.sum_repr (g y)]
    simp only [← b.coord_apply, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [he]
  exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
    ((hf j).mul (hg k)).mul_const _

private theorem coordinates_list_prod_differentiableAt
    {B I J : Type*} {z : ℂ} [Fintype I] [Ring B] [Algebra ℂ B]
    (b : Module.Basis I ℂ B) (f : J → ℂ → B)
    (h : ∀ j i, DifferentiableAt ℂ (fun y => b.repr (f j y) i) z) (l : List J) (i : I) :
    DifferentiableAt ℂ (fun y => b.repr ((l.map fun j => f j y).prod) i) z := by
  induction l generalizing i with
  | nil =>
    change DifferentiableAt ℂ (fun _ : ℂ => b.repr (1 : B) i) z
    exact differentiableAt_const _
  | cons j l ih =>
    exact coordinates_mul_differentiableAt b (h j) ih i

private theorem gaussianCovarianceJointCumulant_coordinate_differentiableAt
    {V : Type*} {z : ℂ} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, DifferentiableAt ℂ (fun y => C y i j) z)
    (X : V → GaussianExternalAlgebra n d) (U : Finset (Fin (2*d))) :
    DifferentiableAt ℂ (fun y => (monomialBasis d).coord U (gaussianCovarianceJointCumulant (C y) X)) z := by
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [map_sum, map_smul, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun r _ => (differentiableAt_const _).mul
    (DifferentiableAt.fun_sum fun f _ => ?_)
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true]
    let moment (j : Fin r) (y : ℂ) := gaussianJointMoment (windowGaussianKernel (C y).transpose)
      (windowGaussianKernel_det_ne_zero (C y).transpose)
      (fun i => gaussianOccurrenceLift (X i)) (Finset.univ.filter fun i => f i = j)
    have hmoment j i : DifferentiableAt ℂ (fun y => (monomialBasis d).repr (moment j y) i) z := by
      simp only [moment, ← Module.Basis.coord_apply, gaussianOccurrenceLift_jointMoment]
      exact externalCovarianceFunctional_coordinate_differentiableAt C hC _ _
    simpa only [List.map_ofFn, Function.comp_def, id_eq, ← Module.Basis.coord_apply, moment] using
      coordinates_list_prod_differentiableAt (monomialBasis d) moment hmoment (List.ofFn id) U
  · simp only [hf, ite_false, map_zero]
    exact differentiableAt_const _

private theorem shellCovariance_differentiableAt_ratio
    (P : GMT20Parameters) (c B : ℝ) (i : Fin (irDim c B))
    (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun t => P.shellCovariance c B 0 t i) z := by
  let x := adaptedMode B ((irEquiv c B).symm i).1.1
  let a := (P.irCutoff c 0 x : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_of_nonneg (P.irCutoff_mem c 0 x).1]
      using (P.irCutoff_mem c 0 x).2
  have hn : 1 + z*a ≠ 0 := by
    have hsmall : ‖z*a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hz
    intro h
    have hNeg : z*a = -1 := by linear_combination h
    simp [hNeg] at hsmall
  unfold GMT20Parameters.shellCovariance GMT20Parameters.absorbedShell
  have hid : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
  have hd : DifferentiableAt ℂ (fun t => 1+t*a) z :=
    (differentiableAt_const _).add (hid.mul_const a)
  exact ((differentiableAt_const _).mul
    (((differentiableAt_const _).mul ((differentiableAt_const _).add hid)).div hd hn)).div_const _

private theorem auxiliaryRead_differentiableAt
    (D : AdaptedInfraredCutoffData) (B : {B : ℝ // 0 < B})
    {r : ℕ} {f : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
    (U : ∀ k, VM (f k) 0) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun t => selectedAuxiliaryBareWordKineticRead D B t β U) z := by
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let T := c/2 * B.val
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  let C (t : ℂ) := Matrix.diagonal (Q.shellCovariance c B.val 0 t)
  let Y (k : Fin (r+1)) := splitAlg (substitute
    (nativeSuccessorPairedJetWord c B.val T a (β k) (fun _ => []) (U k)))
  let F (t : ℂ) := gaussianCovarianceJointCumulant (C t) Y
  let K := (nativeKineticTestTwo c B.val).comp phiEmbed.toLinearMap
  let b := monomialBasis (irDim c B.val)
  have hC i j : DifferentiableAt ℂ (fun t => C t i j) z := by
    by_cases h : i = j
    · subst j
      simpa only [C, Matrix.diagonal_apply_eq] using shellCovariance_differentiableAt_ratio Q c B.val i z hz
    · simpa only [C, Matrix.diagonal_apply_ne _ h] using differentiableAt_const (c := (0 : ℂ))
  change DifferentiableAt ℂ (fun t => ((r+1).factorial : ℂ)⁻¹ * K (F t)) z
  apply DifferentiableAt.const_mul
  have hRead (t : ℂ) : K (F t) = ∑ u, b.coord u (F t) * K (b u) := by
    conv_lhs => rw [← b.sum_repr (F t)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simp only [hRead]
  exact DifferentiableAt.fun_sum fun u _ =>
    (gaussianCovarianceJointCumulant_coordinate_differentiableAt C hC Y u).mul_const _

private theorem norm_sub_le_of_ratioDiscBound
    (F : ℂ → ℂ) (hDiffF : ∀ t : ℂ, ‖t‖ < 1 → DifferentiableAt ℂ F t)
    (C : ℝ) (hC : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖F z‖ ≤ C)
    (z z' : ℂ) (hz : ‖z‖ ≤ 1/4) (hz' : ‖z'‖ ≤ 1/4) :
    ‖F z - F z'‖ ≤ (4*C)*‖z-z'‖ := by
  have hBall (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (1/4)) : ‖t‖ ≤ 1/4 := by
    simpa only [mem_closedBall, dist_zero_right] using ht
  have hDiff (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (1/4)) : DifferentiableAt ℂ F t :=
    hDiffF t ((hBall t ht).trans_lt (by norm_num))
  have hDeriv (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv F t‖ ≤ 4*C := by
    have hSmall (u : ℂ) (hu : u ∈ closedBall t (1/4)) : ‖u‖ ≤ 1/2 := by
      rw [mem_closedBall, dist_eq_norm] at hu
      have h := norm_add_le (u-t) t
      rw [sub_add_cancel] at h
      linarith [hBall t ht]
    have hD : DifferentiableOn ℂ F (closure (ball t (1/4))) := by
      rw [closure_ball t (by norm_num : (1/4 : ℝ) ≠ 0)]
      exact fun u hu => (hDiffF u
        ((hSmall u hu).trans_lt (by norm_num))).differentiableWithinAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show 0 < (1/4 : ℝ) by norm_num) hD.diffContOnCl
      (fun u hu => hC u (hSmall u (sphere_subset_closedBall hu)))
    exact h.trans_eq (by ring)
  exact Convex.norm_image_sub_le_of_norm_deriv_le hDiff hDeriv (convex_closedBall 0 _)
    (by simpa only [mem_closedBall,dist_zero_right] using hz')
    (by simpa only [mem_closedBall,dist_zero_right] using hz)

/-- On the smaller covariance disc the signed kinetic read is Lipschitz
in its incoming ratio, with constants independent of the auxiliary period. -/
theorem selectedAuxiliaryBareWordKineticRead_ratio_lipschitz
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ k, Even (f k)) (β : ∀ k, Fin (f k) → Bool × Bool)
    (M : ℝ≥0∞) (hM : M < ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : {B : ℝ // 0 < B})
      (hB : 1 ≤ B.val) (hSize : 2*Real.pi/c ≤ B.val)
      (U : ∀ k, VM (f k) 0) [∀ k, IsFiniteMeasure (U k).variation],
      let T := c/2*B.val
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
      (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(U k).variation) ≤ M) →
      ∀ (z z' : ℂ), ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 →
        ‖selectedAuxiliaryBareWordKineticRead D B z β U -
          selectedAuxiliaryBareWordKineticRead D B z' β U‖ ≤ K*‖z-z'‖ := by
  intro D c
  obtain ⟨A,G,_,_,H⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  let C := ENNReal.ofReal (packet7C3Parameters D).sqrtDisc * ENNReal.ofReal (G^r) *
    ∏ k : Fin (r+1), ENNReal.ofReal (A^(f k))*M
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne)
  refine ⟨4*C.toReal,by positivity,?_⟩
  intro B hB hSize U _ T hU z z' hz hz'
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  refine norm_sub_le_of_ratioDiscBound _ (auxiliaryRead_differentiableAt D B β U) C.toReal ?_ z z' hz hz'
  intro t ht
  have hBound := H i t B.val B.property ht hB hSize hf β U (fun k => (hU k).trans_lt hM)
  have hF : ‖selectedAuxiliaryBareWordKineticRead D B t β U‖ₑ ≤ C := hBound.trans
    (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => mul_le_mul' le_rfl (hU k)))
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hC hF

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
