-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import Mathlib.Tactic

/-! # The local diagonal contraction with retained fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem gaussian_single_black {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.ι ℂ (blackVector i)) = 0 := by
  have h := gaussianCovarianceFunctional_unbalanced C (fun _ : Fin 1 => i)
    (Fin.elim0 : Fin 0 → Fin n) (by decide : (1 : ℕ) ≠ 0)
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_apply] using h

private theorem gaussian_single_white {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.ι ℂ (whiteVector i)) = 0 := by
  have h := gaussianCovarianceFunctional_unbalanced C (Fin.elim0 : Fin 0 → Fin n)
    (fun _ : Fin 1 => i) (by decide : (0 : ℕ) ≠ 1)
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_apply] using h

/-- A single original pair yields its contraction and its retained
pair in the same field units. Mixed terms with one integrated field
have zero Gaussian mean. -/
theorem physicalTorusField_shellMoment_pair {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    finiteVolumeShellMoment C LinearMap.id LinearMap.id (pair i j) =
      C i j • (1 : Algebra n) + pair i j := by
  let L := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)
  let R := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)
  let b := ExteriorAlgebra.ι ℂ (blackVector i)
  let w := ExteriorAlgebra.ι ℂ (whiteVector j)
  let bf := ExteriorAlgebra.map L b
  let wf := ExteriorAlgebra.map L w
  let bs := ExteriorAlgebra.map R b
  let ws := ExteriorAlgebra.map R w
  have hb : ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) b = bf + bs := by
    simp only [b,bf,bs,ExteriorAlgebra.map_apply_ι]
    rw [← map_add]
    congr 1 <;> ext <;> simp [L,R]
  have hw : ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) w = wf + ws := by
    simp only [w,wf,ws,ExteriorAlgebra.map_apply_ι]
    rw [← map_add]
    congr 1 <;> ext <;> simp [L,R]
  have hpair : gaussianCovarianceFunctional C (b*w) = C i j := by
    have h := gaussianCovarianceFunctional_pairWord C (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
    simpa [b,w,pair,psiB,psiW,blackVector,whiteVector,Matrix.det_fin_one] using h
  have hmean : gaussianCovarianceFunctional C (1 : Algebra n) = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
  have hswap : bs * wf = -(wf * bs) := by
    simp only [b,w,bs,wf,ExteriorAlgebra.map_apply_ι]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _)
  have hff : externalCovarianceFunctional C (bf*wf) = C i j • (1 : Algebra n) := by
    have h := externalCovarianceFunctional_separated C (b*w) (1 : Algebra n)
    simpa only [map_mul,map_one,mul_one,hpair,bf,wf,L,R] using h
  have hfs : externalCovarianceFunctional C (bf*ws) = 0 := by
    have h := externalCovarianceFunctional_separated C b w
    simpa only [b,bf,ws,L,R,gaussian_single_black,zero_smul] using h
  have hsf : externalCovarianceFunctional C (bs*wf) = 0 := by
    have h := externalCovarianceFunctional_separated C w b
    rw [hswap,map_neg]
    simp only [w,wf,bs,L,R,gaussian_single_white,zero_smul] at h ⊢
    rw [h,neg_zero]
  have hss : externalCovarianceFunctional C (bs*ws) = pair i j := by
    have h := externalCovarianceFunctional_separated C (1 : Algebra n) (b*w)
    simpa only [map_mul,map_one,one_mul,one_smul,hmean,bs,ws,L,R,b,w,pair,psiB,psiW,blackVector,whiteVector] using h
  change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) (b*w)) = _
  rw [map_mul,hb,hw,add_mul,mul_add,mul_add,map_add,map_add,map_add,hff,hfs,hsf,hss]
  simp only [add_zero,zero_add]

/-- At a retained mode the quadratic normalization scales both emitted
generators. The remaining local quadratic has coefficient `a/den`.
This identity tests the factors on an actual pair with both a
contracted and a retained part. -/
theorem physicalTorusField_shellMoment_diagonalPair_absorb {n : ℕ}
    (g : Fin n → ℂ) (a : ℂ) (i : Fin n) (hden : 1 + g i * a ≠ 0) :
    let den := 1 + g i * a

    let p := pair i i
    let P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := den⁻¹ • LinearMap.id
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id (p * (1 + a • p)) =
      den • ((1 + (a / den) • p) *
        finiteVolumeShellMoment (Matrix.diagonal fun j => g j / (1+g j*a))
          LinearMap.id P p) := by
  intro den p P
  have hp : p*p = 0 := by
    simpa only [pow_two,p,pair,psiB,psiW,blackVector,whiteVector] using
      generator_pair_sq_zero n (blackVector i) (whiteVector i)
  have hmul : p*(1+a • p) = p := by rw [mul_add,mul_one,mul_smul_comm,hp,smul_zero,add_zero]
  have hP : ExteriorAlgebra.map P p = (den⁻¹)^2 • p := by
    simp only [p,pair,psiB,psiW,P, map_mul,ExteriorAlgebra.map_apply_ι,LinearMap.smul_apply,
      LinearMap.id_apply,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
  rw [hmul, shellMoment_project_survivors _ P p]
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id (pair i i) =
    den • ((1+(a/den) • p) * ExteriorAlgebra.map P
      (finiteVolumeShellMoment (Matrix.diagonal fun j => g j / (1+g j*a))
        LinearMap.id LinearMap.id (pair i i)))
  rw [physicalTorusField_shellMoment_pair, physicalTorusField_shellMoment_pair, map_add,map_smul,map_one]
  simp only [Matrix.diagonal_apply_eq, ← show p = pair i i from rfl,hP,
    smul_add, smul_smul, add_mul, one_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    mul_one, hp, smul_zero, add_zero]
  match_scalars <;> dsimp only [den] <;> field_simp [hden] <;> ring

end TiltedIsing.Impl.RG.Packet3

