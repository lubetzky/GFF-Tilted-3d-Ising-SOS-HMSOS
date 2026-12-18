-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldQuadratic
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # Finite compensation in the presence of surviving field generators -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

noncomputable local instance fieldRatModule (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Module ℚ (ExteriorAlgebra ℂ M) :=
  Module.compHom _ (algebraMap ℚ ℂ)

noncomputable local instance fieldRatTower (M : Type*) [AddCommGroup M] [Module ℂ M] :
    IsScalarTower ℚ ℂ (ExteriorAlgebra ℂ M) :=
  IsScalarTower.of_compHom ℚ ℂ _

private theorem field_map_quadratic {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : GeneratorSpace n →ₗ[ℂ] M) (A : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.map f (bilinearForm n A) =
      vacuumPlanarSpatial_fieldQuadratic A (f ∘ blackVector) (f ∘ whiteVector) := by
  simp only [vacuumPlanarSpatial_fieldQuadratic,bilinearForm,map_sum,map_smul,map_mul,
    pair,psiB,psiW,blackVector,whiteVector,Function.comp_apply,ExteriorAlgebra.map_apply_ι]

private theorem field_pair_commute {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b w : M) (Z : ExteriorAlgebra ℂ M) :
    Commute (ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ w) Z := by
  induction Z using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | ι v =>
    have swap (x y : M) : ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y =
        -(ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ x) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
    change (_ * _) * _ = _ * (_ * _)
    rw [mul_assoc,swap w v,mul_neg, ← mul_assoc,swap b v,neg_mul,neg_neg,mul_assoc]
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

private theorem field_map_quadratic_commute {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : GeneratorSpace n →ₗ[ℂ] M) (A : Matrix (Fin n) (Fin n) ℂ) (Z : ExteriorAlgebra ℂ M) :
    Commute (ExteriorAlgebra.map f (bilinearForm n A)) Z := by
  rw [field_map_quadratic]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  exact (field_pair_commute _ _ Z).smul_left _

private theorem field_map_exp {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : GeneratorSpace n →ₗ[ℂ] M) (A : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.map f (bilinearExp n A) =
      IsNilpotent.exp (ExteriorAlgebra.map f (bilinearForm n A)) := by
  rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
  exact IsNilpotent.map_exp ⟨_,bilinearForm_pow_eq_zero A⟩ _

private theorem field_map_exp_commute {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : GeneratorSpace n →ₗ[ℂ] M) (A : Matrix (Fin n) (Fin n) ℂ) (Z : ExteriorAlgebra ℂ M) :
    Commute (ExteriorAlgebra.map f (bilinearExp n A)) Z := by
  simp only [bilinearExp,finiteExp,map_sum,map_smul,map_pow]
  apply Commute.sum_left
  intro k _
  exact ((field_map_quadratic_commute f A Z).pow_left k).smul_left _

private theorem field_partialBerezin_mul {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (A : Algebra d) (X : GaussianExternalAlgebra n d) :
    let L := firstStepExternalUnnormalizedGaussian (d := d) (0 : Matrix (Fin n) (Fin n) ℂ)
    let i := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
    let j := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
    L (X * (i (bilinearExp n K) * j A)) =
      firstStepExternalUnnormalizedGaussian K X * A := by
  intro L i j
  let f := L.comp (LinearMap.mulRight ℂ (i (bilinearExp n K) * j A))
  let g := (LinearMap.mulRight ℂ A).comp (firstStepExternalUnnormalizedGaussian (d := d) K)
  have he : f = g := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r,s,t,b,w,e,_,_,rfl⟩
    let V := gaussianColourWord b w
    let W := ExteriorAlgebra.ιMulti ℂ t e
    change L ((i V * j W) * (i (bilinearExp n K) * j A)) =
      firstStepExternalUnnormalizedGaussian K (i V * j W) * A
    have hcomm : i (bilinearExp n K) * j W = j W * i (bilinearExp n K) :=
      (field_map_exp_commute (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) K (j W)).eq
    rw [← mul_assoc (i V * j W),mul_assoc (i V), ← hcomm, ← mul_assoc (i V), ← map_mul,
      mul_assoc, ← map_mul]
    change firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin n) (Fin n) ℂ)
      (i (V * bilinearExp n K) * j (W*A)) = _
    rw [firstStepExternalUnnormalizedGaussian_separated,firstStepExternalUnnormalizedGaussian_separated]
    have h0 : bilinearExp n (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
      simp [bilinearForm]
    rw [h0,mul_one,smul_mul_assoc]
  exact LinearMap.congr_fun he X

private theorem field_complete_square_exp {n : ℕ}
    (K J P Q : Matrix (Fin n) (Fin n) ℂ)
    (hp : P.transpose * (K+J) + J = 0) (hq : (K+J) * Q + J = 0) :
    let S := firstStepGaussianLinearGeneratorMap (fun i j => P i j) (fun i j => Q i j)
    let i := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)
    let j := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)
    let f := LinearMap.id.prod S
    let g := LinearMap.id.prod (S + LinearMap.id)
    ExteriorAlgebra.map f (bilinearExp n K) * ExteriorAlgebra.map g (bilinearExp n J) =
      ExteriorAlgebra.map i (bilinearExp n (K+J)) *
        ExteriorAlgebra.map j (bilinearExp n (P.transpose*J + J)) := by
  intro S i j f g
  let b := i ∘ (blackVector : Fin n → GeneratorSpace n)
  let w := i ∘ (whiteVector : Fin n → GeneratorSpace n)
  let B := j ∘ (blackVector : Fin n → GeneratorSpace n)
  let W := j ∘ (whiteVector : Fin n → GeneratorSpace n)
  let b' := b + fun k => ∑ a, P k a • B a
  let w' := w + fun k => ∑ a, Q k a • W a
  have hb : f ∘ blackVector = b' := by
    funext k
    simp only [f,b',b,B, Function.comp_apply, Pi.add_apply, ← map_smul, ← map_sum]
    change (blackVector k, S (blackVector k)) = i (blackVector k) + j (∑ a, P k a • blackVector a)
    rw [firstStepGaussianLinearGeneratorMap_black]
    change (_, _) = (_, 0) + (0, _)
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hw : f ∘ whiteVector = w' := by
    funext k
    simp only [f,w',w,W, Function.comp_apply, Pi.add_apply, ← map_smul, ← map_sum]
    change (whiteVector k, S (whiteVector k)) = i (whiteVector k) + j (∑ a, Q k a • whiteVector a)
    rw [firstStepGaussianLinearGeneratorMap_white]
    change (_, _) = (_, 0) + (0, _)
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hg (v : GeneratorSpace n) : g v = f v + j v := by
    change (v, S v + v) = (v, S v) + (0, v)
    exact Prod.ext (add_zero _).symm rfl
  have hB : g ∘ blackVector = b'+B := by
    rw [← hb]
    funext k
    exact hg _
  have hW : g ∘ whiteVector = w'+W := by
    rw [← hw]
    funext k
    exact hg _
  have he : ExteriorAlgebra.map f (bilinearForm n K) + ExteriorAlgebra.map g (bilinearForm n J) =
      ExteriorAlgebra.map i (bilinearForm n (K+J)) +
        ExteriorAlgebra.map j (bilinearForm n (P.transpose*J + J)) := by
    simp only [field_map_quadratic,hb,hw,hB,hW]
    exact vacuumPlanarSpatial_completeFieldQuadratic K J P Q hp hq b w B W
  have hn (D : Matrix (Fin n) (Fin n) ℂ) :
      IsNilpotent (bilinearForm n D) :=
    ⟨_,bilinearForm_pow_eq_zero D⟩
  simp only [field_map_exp]
  rw [← IsNilpotent.exp_add_of_commute (field_map_quadratic_commute f K _)
      ((hn K).map (ExteriorAlgebra.map f)) ((hn J).map (ExteriorAlgebra.map g)), he]
  exact IsNilpotent.exp_add_of_commute (field_map_quadratic_commute i _ _)
    ((hn _).map (ExteriorAlgebra.map i)) ((hn _).map (ExteriorAlgebra.map j))

private theorem field_moment_complete_square {n : ℕ}
    (K J P Q : Matrix (Fin n) (Fin n) ℂ) (Z : Algebra n)
    (hp : P.transpose * (K+J) + J = 0) (hq : (K+J) * Q + J = 0) :
    let S := firstStepGaussianLinearGeneratorMap (fun i j => P i j) (fun i j => Q i j)
    firstStepExternalUnnormalizedGaussian K
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod
        LinearMap.id) (Z * bilinearExp n J)) =
      firstStepExternalUnnormalizedGaussian (K+J)
        (ExteriorAlgebra.map (LinearMap.id.prod (S+LinearMap.id)) Z) *
        bilinearExp n (P.transpose*J + J) := by
  intro S
  let i := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)
  let j := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)
  let f := LinearMap.id.prod S
  let g := LinearMap.id.prod (S + LinearMap.id)
  let E := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id
  let L := firstStepExternalUnnormalizedGaussian (d := n) (0 : Matrix (Fin n) (Fin n) ℂ)
  let shift := f ∘ₗ LinearMap.fst ℂ (GeneratorSpace n) (GeneratorSpace n) +
    j ∘ₗ LinearMap.snd ℂ (GeneratorSpace n) (GeneratorSpace n)
  have hi : shift.comp i = f := by
    apply LinearMap.ext
    intro x
    change (x, S x) + (0, (0 : GeneratorSpace n)) = (x, S x)
    exact add_zero _
  have he : shift.comp E = g := by
    apply LinearMap.ext
    intro x
    change (x, S x) + (0,x) = (x, S x + x)
    exact Prod.ext (add_zero _) rfl
  let X := ExteriorAlgebra.map E (Z * bilinearExp n J)
  have hL : L (X * ExteriorAlgebra.map i (bilinearExp n K)) =
      firstStepExternalUnnormalizedGaussian K X := by
    simpa only [map_one,mul_one] using field_partialBerezin_mul K (1 : Algebra n) X
  rw [← hL]
  rw [← vacuumPlanarSpatial_externalBerezin_shift S (X * ExteriorAlgebra.map i (bilinearExp n K))]
  change L (ExteriorAlgebra.map shift (X * ExteriorAlgebra.map i (bilinearExp n K))) = _
  simp only [X,map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,he,hi]
  rw [mul_assoc, ← (field_map_exp_commute f K (ExteriorAlgebra.map g (bilinearExp n J))).eq,
    show ExteriorAlgebra.map f (bilinearExp n K) * ExteriorAlgebra.map g (bilinearExp n J) = _ from
      field_complete_square_exp K J P Q hp hq]
  exact field_partialBerezin_mul (K+J) _ (ExteriorAlgebra.map g Z)

/-- Absorb a compensating quadratic into a nonsingular finite shell.
Both emitted colours receive their full inverse matrix. -/
theorem vacuumPlanarSpatial_absorbField_of_det_ne_zero
    {n : ℕ} (C J : Matrix (Fin n) (Fin n) ℂ) (Z : Algebra n)
    (hC : C.det ≠ 0) (hA : (1 + J.transpose * C).det ≠ 0) :
    let A := 1 + J.transpose * C
    let B := 1 + C * J.transpose
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap
      (fun i j => B⁻¹ i j) (fun i j => (A.transpose)⁻¹ i j)
    let Q := J - J * K.transpose * J
    finiteVolumeShellMoment C LinearMap.id LinearMap.id (Z * bilinearExp n J) =
      A.det • (bilinearExp n Q * finiteVolumeShellMoment K LinearMap.id R Z) := by
  intro A B K R Q
  let H := C.transpose⁻¹
  have hCt : IsUnit C.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hH : IsUnit H.det := Matrix.isUnit_nonsing_inv_det _ hCt
  have hHA : H+J = H * A.transpose := by
    simp only [A,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.mul_add,Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hCt,Matrix.one_mul]
  have hHB : H+J = B.transpose * H := by
    simp only [B,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hCt,Matrix.mul_one]
  have hD : (H+J).det = H.det * A.det := by
    rw [hHA,Matrix.det_mul,Matrix.det_transpose]
  have hHJ : IsUnit (H+J).det := isUnit_iff_ne_zero.mpr (hD.trans_ne (mul_ne_zero hH.ne_zero hA))
  have hHC : H⁻¹.transpose = C := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hCt,Matrix.transpose_transpose]
  have hHK : (H+J)⁻¹.transpose = K := by
    rw [hHA,Matrix.mul_inv_rev,Matrix.transpose_mul,hHC,Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]
  let P := B⁻¹ - 1
  let U := (A.transpose)⁻¹ - 1
  have hBt : IsUnit B.transpose.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_transpose,show B.det = A.det from Matrix.det_one_add_mul_comm _ _]
    exact hA)
  have hAt : IsUnit A.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hp : P.transpose * (H+J) + J = 0 := by
    rw [show P.transpose = B.transpose⁻¹ - 1 by
      simp only [P,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_nonsing_inv]]
    rw [sub_mul,one_mul,show B.transpose⁻¹*(H+J) = H by
      rw [hHB, ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hBt,Matrix.one_mul]]
    abel
  have hq : (H+J)*U + J = 0 := by
    rw [show U = (A.transpose)⁻¹ - 1 from rfl,Matrix.mul_sub,Matrix.mul_one,
      show (H+J)*A.transpose⁻¹ = H by
        rw [hHA,Matrix.mul_nonsing_inv_cancel_right _ _ hAt]]
    abel
  have hPT : P.transpose = -J * (H+J)⁻¹ := by
    have h := eq_neg_of_add_eq_zero_left hp
    rw [← h,Matrix.mul_nonsing_inv_cancel_right _ _ hHJ]
  have hQ : P.transpose*J + J = Q := by
    have he : K.transpose = (H+J)⁻¹ := by rw [← hHK,Matrix.transpose_transpose]
    rw [hPT,Matrix.neg_mul,Matrix.neg_mul]
    simp only [Q,he,sub_eq_add_neg,add_comm]
  let S := firstStepGaussianLinearGeneratorMap (fun i j => P i j) (fun i j => U i j)
  have hR : S + LinearMap.id = R := by
    apply diracGenerator_linear_ext
    · intro i
      simp only [S,R,LinearMap.add_apply,LinearMap.id_apply,firstStepGaussianLinearGeneratorMap_black,
        P,Matrix.sub_apply, sub_smul,Finset.sum_sub_distrib]
      rw [show (∑ j, (1 : Matrix (Fin n) (Fin n) ℂ) i j • blackVector j) = blackVector i by
        simp [Matrix.one_apply]]
      abel
    · intro i
      simp only [S,R,LinearMap.add_apply,LinearMap.id_apply,firstStepGaussianLinearGeneratorMap_white,
        U,Matrix.sub_apply, sub_smul,Finset.sum_sub_distrib]
      rw [show (∑ j, (1 : Matrix (Fin n) (Fin n) ℂ) i j • whiteVector j) = whiteVector i by
        simp [Matrix.one_apply]]
      abel
  have h := field_moment_complete_square H J P U Z hp hq
  dsimp only at h
  change _ = firstStepExternalUnnormalizedGaussian (H+J)
    (ExteriorAlgebra.map (LinearMap.id.prod (S + LinearMap.id)) Z) *
      bilinearExp n (P.transpose*J + J) at h
  rw [hR,hQ,firstStepExternalUnnormalizedGaussian_eq H hH.ne_zero,hHC,
    firstStepExternalUnnormalizedGaussian_eq (H+J) hHJ.ne_zero,hHK,hD] at h
  apply (smul_right_inj (M := Algebra n) hH.ne_zero).mp
  simpa only [finiteVolumeShellMoment, LinearMap.smul_apply, smul_mul_assoc,
    mul_smul, (bilinearExp_commute Q _).eq] using h

end TiltedIsing.Impl.RG.Packet3

