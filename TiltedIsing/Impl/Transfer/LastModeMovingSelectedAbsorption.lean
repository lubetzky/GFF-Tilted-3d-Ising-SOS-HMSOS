-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorAbsorption
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks

/-! # Quadratic absorption of the integrated modes with selected fields -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped TensorProduct

private theorem lastMode_externalGaussian_mul_survivor {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) (Y : Algebra d) :
    externalCovarianceFunctional C
      (X * ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) Y) =
      externalCovarianceFunctional C X * Y := by
  let U := GeneratorSpace n
  let V := GeneratorSpace d
  let E := ExteriorAlgebra.prodEquivTensor ℂ U V
  let I := GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i U) (fun i : ℕ => ⋀[ℂ]^i V)
  obtain ⟨Z, rfl⟩ := (I.trans E.symm.toLinearEquiv).surjective X
  induction Z using TensorProduct.inductionOn with
  | tmul A B =>
    change externalCovarianceFunctional C (E.symm (A ᵍ⊗ₜ[ℂ] B) * _) =
      externalCovarianceFunctional C (E.symm (A ᵍ⊗ₜ[ℂ] B)) * Y
    rw [ExteriorAlgebra.prodEquivTensor_symm_tmul, mul_assoc, ← map_mul,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated,
      smul_mul_assoc]
  | add A B hA hB =>
    simp only [map_add, add_mul, hA, hB]

private theorem lastMode_bilinearExp_eq_nilpotent {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n K = IsNilpotent.exp (bilinearForm n K) := by
  rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
  unfold bilinearExp finiteExp
  apply Finset.sum_congr rfl
  intro k _
  calc
    ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
        (((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm n K ^ k) := by
          congr 1
    _ = ((Nat.factorial k : ℚ)⁻¹ : ℚ) • bilinearForm n K ^ k := by
      rw [← Rat.cast_inv]
      exact grassmann_rat_smul _ _

/-- Absorb a diagonal quadratic correction into the discarded covariance.
Its selected part is an explicit exterior exponential. The determinant
ratio uses only discarded eigenvalues, including at a singular twist
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedMoment_absorption_of_nonzero {n d : ℕ}
    (S : Finset (Fin n)) (χ μ ν jet : Fin n → ℂ)
    (hχ : ∀ i, i ∉ S → χ i = 0)
    (hμ : ∀ i, χ i ≠ 0 → μ i ≠ 0) (hν : ∀ i, χ i ≠ 0 → ν i ≠ 0)
    (hjet : ∀ i, μ i - ν i = χ i * jet i)
    (hzero : ∀ i ∈ S, χ i = 0 → jet i = 0)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hψ : ∀ i ∈ S, ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0)
    (X : Algebra n) :
    let A := bilinearForm n (Matrix.diagonal jet)
    let B := ExteriorAlgebra.map ψ A
    finiteVolumeShellMoment (Matrix.diagonal fun i => χ i / μ i) LinearMap.id ψ X *
        IsNilpotent.exp B =
      (∏ i, if χ i = 0 then 1 else ν i / μ i) •
        finiteVolumeShellMoment (Matrix.diagonal fun i => χ i / ν i) LinearMap.id ψ
          (X * IsNilpotent.exp A) := by
  classical
  intro A B
  let U := GeneratorSpace n
  let V := GeneratorSpace d
  let l := ExteriorAlgebra.map (LinearMap.inl ℂ U V)
  let r := ExteriorAlgebra.map (LinearMap.inr ℂ U V)
  let P := finiteVolumeActiveModeProjection S
  let M := ExteriorAlgebra.map (P.prod ψ)
  let a i := if i ∈ S then jet i else 0
  let b i := if i ∈ S then 0 else jet i
  let A₁ := bilinearForm n (Matrix.diagonal a)
  let A₂ := bilinearForm n (Matrix.diagonal b)
  have hsum : A = A₁ + A₂ := by
    rw [← bilinearForm_add, Matrix.diagonal_add]
    apply congrArg (fun f => bilinearForm n (Matrix.diagonal f))
    funext i
    by_cases hi : i ∈ S <;> simp [a, b, hi]
  have hdiag (g : Fin n → ℂ) :
      bilinearForm n (Matrix.diagonal g) = ∑ i, g i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hpair (i : Fin n) : pair i i =
      ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i) := rfl
  have h₁ : M A₁ = l A₁ := by
    simp only [A₁, hdiag, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · obtain ⟨hb, hw⟩ := hψ i hi
      simp [M, P, l, hpair, hi, hb, hw]
    · simp [a, hi]
  have h₂ : M A₂ = r B := by
    simp only [A₂, B, A, hdiag, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · obtain ⟨hb, hw⟩ := hψ i hi
      simp [M, r, hpair, b, hi, hb, hw]
    · simp [M, P, r, hpair, b, hi]
  have hnil₁ : IsNilpotent A₁ := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hnil₂ : IsNilpotent A₂ := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hnilB : IsNilpotent B := ⟨_, by rw [← map_pow, bilinearForm_pow_eq_zero, map_zero]⟩
  have hexp : M (IsNilpotent.exp A) =
      l (bilinearExp n (movingSlowJetKernel a)) * r (IsNilpotent.exp B) := by
    rw [hsum, IsNilpotent.exp_add_of_commute (bilinearForm_commute _ _) hnil₁ hnil₂,
      map_mul, IsNilpotent.map_exp hnil₁, IsNilpotent.map_exp hnil₂, h₁, h₂,
      ← IsNilpotent.map_exp hnil₁, ← IsNilpotent.map_exp hnilB,
      lastMode_bilinearExp_eq_nilpotent]
    rfl
  have hcomm : Commute (l (bilinearExp n (movingSlowJetKernel a))) (M X) := by
    change Commute (l (bilinearExp n (Matrix.diagonal a))) (M X)
    have hl : l (bilinearExp n (Matrix.diagonal a)) = M (bilinearExp n (Matrix.diagonal a)) := by
      rw [lastMode_bilinearExp_eq_nilpotent]
      change l (IsNilpotent.exp A₁) = M (IsNilpotent.exp A₁)
      rw [IsNilpotent.map_exp hnil₁ l, IsNilpotent.map_exp hnil₁ M, h₁]
    rw [hl]
    exact (bilinearExp_commute (Matrix.diagonal a) X).map M
  rw [← finiteVolumeShellMoment_diagonal_project_noise S _ (fun i hi => by simp [hχ i hi]),
    ← finiteVolumeShellMoment_diagonal_project_noise S _ (fun i hi => by simp [hχ i hi])]
  change externalCovarianceFunctional _ (M X) * IsNilpotent.exp B =
    _ • externalCovarianceFunctional _ (M (X * IsNilpotent.exp A))
  rw [map_mul, hexp, ← mul_assoc, hcomm.eq.symm, lastMode_externalGaussian_mul_survivor,
    ← smul_mul_assoc]
  congr 1
  apply lastMode_activeExternalGaussian_absorption_of_nonzero χ μ ν a hμ hν
  · intro i
    by_cases hi : i ∈ S
    · simpa only [a, ite_eq_left hi] using hjet i
    · simpa [a, hi, hχ i hi] using hjet i
  · intro i hi
    by_cases hs : i ∈ S
    · simp [a, hs, hzero i hs hi]
    · simp [a, hs]

end TiltedIsing.Impl.Transfer
