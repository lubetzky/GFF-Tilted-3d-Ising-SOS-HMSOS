-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalBlocks
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalPair
import Mathlib.Tactic

/-! # Diagonal quadratic absorption on one actual mode algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem shellMoment_one {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    finiteVolumeShellMoment C LinearMap.id P (1 : Algebra n) = 1 := by
  have h := externalCovarianceFunctional_separated C (1 : Algebra n) (1 : Algebra d)
  have hC : gaussianCovarianceFunctional C (1 : Algebra n) = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
  simpa only [finiteVolumeShellMoment,map_one,one_mul,hC,one_smul] using h

private theorem shellMoment_generator_of_mean_zero {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (x : GeneratorSpace n)
    (hx : gaussianCovarianceFunctional C (ExteriorAlgebra.ι ℂ x) = 0) :
    finiteVolumeShellMoment C LinearMap.id P (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (P x) := by
  let L := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)
  let R := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)
  have h : (LinearMap.id.prod P) x = L x + R (P x) := by
    ext <;> simp [L,R]
  have hleft := externalCovarianceFunctional_separated C
    (ExteriorAlgebra.ι ℂ x) (1 : Algebra d)
  have hright := externalCovarianceFunctional_separated C
    (1 : Algebra n) (ExteriorAlgebra.ι ℂ (P x))
  have hC : gaussianCovarianceFunctional C (1 : Algebra n) = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
  simp only [map_one,mul_one,hx,zero_smul,ExteriorAlgebra.map_apply_ι] at hleft
  simp only [map_one,one_mul,hC,one_smul,ExteriorAlgebra.map_apply_ι] at hright
  simp only [finiteVolumeShellMoment,ExteriorAlgebra.map_apply_ι,h,map_add]
  change externalCovarianceFunctional C (ExteriorAlgebra.ι ℂ (L x)) +
    externalCovarianceFunctional C (ExteriorAlgebra.ι ℂ (R (P x))) = _
  rw [hleft,hright,zero_add]

/-- At a single site in the diagonal Fourier carrier, the compensating
quadratic is absorbed with the original determinant factor. The same
reciprocal scales each retained generator, and the integrated
covariance divides by that reciprocal's denominator only once. -/
theorem physicalTorusField_shellMoment_diagonalMode_absorb {n : ℕ}
    (g : Fin n → ℂ) (a : ℂ) (i : Fin n) (hden : 1 + g i * a ≠ 0)
    (X : Algebra n) (hX : X ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n)))) :
    let den := 1 + g i*a
    let p := pair i i
    let P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := den⁻¹ • LinearMap.id
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id (X * (1+a • p)) =
      den • ((1 + (a/den) • p) *
        finiteVolumeShellMoment (Matrix.diagonal fun j => g j / (1+g j*a)) LinearMap.id P X) := by
  intro den p P
  let C := Matrix.diagonal g
  let Cp := Matrix.diagonal fun j => g j / (1+g j*a)
  let lhs (X : Algebra n) := finiteVolumeShellMoment C LinearMap.id LinearMap.id (X * (1+a • p))
  let rhs (X : Algebra n) := den • ((1+(a/den) • p) * finiteVolumeShellMoment Cp LinearMap.id P X)
  have h₁ : lhs 1 = rhs 1 := by
    unfold lhs rhs
    rw [one_mul,shellMoment_one,mul_one]
    have hl : finiteVolumeShellMoment C LinearMap.id LinearMap.id (1+a • p) =
        finiteVolumeShellMoment C LinearMap.id LinearMap.id (1 : Algebra n) +
          a • finiteVolumeShellMoment C LinearMap.id LinearMap.id p := by
      simp only [finiteVolumeShellMoment,map_add,map_smul]
    have hpair : finiteVolumeShellMoment C LinearMap.id LinearMap.id p = g i • (1 : Algebra n) + p := by
      simpa only [C,p,Matrix.diagonal_apply_eq] using
        physicalTorusField_shellMoment_pair (Matrix.diagonal g) i i
    rw [hl,shellMoment_one,hpair]
    simp only [smul_add,smul_smul]
    have hden' : 1 + a * g i ≠ 0 := by simpa only [mul_comm a (g i)] using hden
    match_scalars <;> dsimp only [den] <;> field_simp [hden, hden'] <;> ring
  have hgen (x : GeneratorSpace n)
      (hzero : ∀ C : Matrix (Fin n) (Fin n) ℂ, gaussianCovarianceFunctional C (ExteriorAlgebra.ι ℂ x) = 0)
      (hxp : ExteriorAlgebra.ι ℂ x * p = 0) (hpx : p * ExteriorAlgebra.ι ℂ x = 0) :
      lhs (ExteriorAlgebra.ι ℂ x) = rhs (ExteriorAlgebra.ι ℂ x) := by
    unfold lhs rhs
    rw [mul_add,mul_one,mul_smul_comm,hxp,smul_zero,add_zero,
      shellMoment_generator_of_mean_zero _ _ _ (hzero _),
      shellMoment_generator_of_mean_zero _ _ _ (hzero _)]
    simp only [LinearMap.smul_apply,LinearMap.id_apply,P,map_smul,add_mul,one_mul,
      mul_smul_comm,smul_mul_assoc,hpx,smul_zero,add_zero,smul_smul]
    rw [mul_inv_cancel₀ (show den ≠ 0 from hden),one_smul]
  have hb : lhs (ExteriorAlgebra.ι ℂ (blackVector i)) = rhs (ExteriorAlgebra.ι ℂ (blackVector i)) := by
    apply hgen _ (fun C => gaussian_single_black C i)
    · change ExteriorAlgebra.ι ℂ (blackVector i) *
        (ExteriorAlgebra.ι ℂ (blackVector i)*ExteriorAlgebra.ι ℂ (whiteVector i)) = 0
      rw [← mul_assoc,generator_sq_zero,zero_mul]
    · change (ExteriorAlgebra.ι ℂ (blackVector i)*ExteriorAlgebra.ι ℂ (whiteVector i)) *
        ExteriorAlgebra.ι ℂ (blackVector i) = 0
      rw [mul_assoc,generator_anticommute n (whiteVector i) (blackVector i),mul_neg, ← mul_assoc,
        generator_sq_zero,zero_mul,neg_zero]
  have hw : lhs (ExteriorAlgebra.ι ℂ (whiteVector i)) = rhs (ExteriorAlgebra.ι ℂ (whiteVector i)) := by
    apply hgen _ (fun C => gaussian_single_white C i)
    · change ExteriorAlgebra.ι ℂ (whiteVector i) *
        (ExteriorAlgebra.ι ℂ (blackVector i)*ExteriorAlgebra.ι ℂ (whiteVector i)) = 0
      rw [← mul_assoc,generator_anticommute n (whiteVector i) (blackVector i),neg_mul,mul_assoc,
        generator_sq_zero,mul_zero,neg_zero]
    · change (ExteriorAlgebra.ι ℂ (blackVector i)*ExteriorAlgebra.ι ℂ (whiteVector i)) *
        ExteriorAlgebra.ι ℂ (whiteVector i) = 0
      rw [mul_assoc,generator_sq_zero,mul_zero]
  have hp : lhs p = rhs p := physicalTorusField_shellMoment_diagonalPair_absorb g a i hden
  change lhs X = rhs X
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,s,b,w,hb',hw',rfl⟩ := hx
    have heB (l : Fin r) : b l = i := Set.mem_singleton_iff.mp (hb' l)
    have heW (l : Fin s) : w l = i := Set.mem_singleton_iff.mp (hw' l)
    by_cases hr : r ≤ 1
    · by_cases hs : s ≤ 1
      · interval_cases r <;> interval_cases s
        · simpa only [gaussianColourWord,ExteriorAlgebra.ιMulti_zero_apply,one_mul] using h₁
        · simpa [gaussianColourWord,ExteriorAlgebra.ιMulti_succ_apply,heW] using hw
        · simpa [gaussianColourWord,ExteriorAlgebra.ιMulti_succ_apply,heB] using hb
        · simpa [p,pair,psiB,psiW,blackVector,whiteVector,gaussianColourWord,
            ExteriorAlgebra.ιMulti_succ_apply,heB,heW] using hp
      · have hz : ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ w) = 0 := by
          apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
          intro h
          have he := h (show (whiteVector ∘ w) ⟨0,by omega⟩ =
            (whiteVector ∘ w) ⟨1,by omega⟩ by simp [heW])
          exact Nat.zero_ne_one (congrArg Fin.val he)
        simp [lhs,rhs,gaussianColourWord,hz,finiteVolumeShellMoment]
    · have hz : ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ b) = 0 := by
        apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
        intro h
        have he := h (show (blackVector ∘ b) ⟨0,by omega⟩ =
          (blackVector ∘ b) ⟨1,by omega⟩ by simp [heB])
        exact Nat.zero_ne_one (congrArg Fin.val he)
      simp [lhs,rhs,gaussianColourWord,hz,finiteVolumeShellMoment]
  | zero => simp [lhs,rhs,finiteVolumeShellMoment]
  | add x y _ _ hx hy =>
    have hl : lhs (x+y) = lhs x + lhs y := by
      simp only [lhs,finiteVolumeShellMoment,add_mul,map_add]
    have hr : rhs (x+y) = rhs x + rhs y := by
      simp only [rhs,finiteVolumeShellMoment,map_add,mul_add,smul_add]
    rw [hl,hr,hx,hy]
  | smul a x _ hx =>
    simp only [lhs,rhs, finiteVolumeShellMoment, smul_mul_assoc,map_smul,mul_smul_comm,smul_comm _ a] at hx ⊢
    rw [hx]

end TiltedIsing.Impl.RG.Packet3

