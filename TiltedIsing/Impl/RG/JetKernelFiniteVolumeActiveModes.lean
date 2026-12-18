-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import Mathlib.Tactic

/-! # The active-mode projection in a finite diagonal Fourier chart -/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Drop every black and white Fourier generator whose mode index is
outside the active subset. -/
@[expose] noncomputable def finiteVolumeActiveModeProjection {n : ℕ}
    (S : Finset (Fin n)) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i => if i ∈ S then Pi.single i 1 else 0)
    (fun i => if i ∈ S then Pi.single i 1 else 0)

@[simp] theorem finiteVolumeActiveModeProjection_black {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) :
    finiteVolumeActiveModeProjection S (blackVector i) = if i ∈ S then blackVector i else 0 := by
  by_cases hi : i ∈ S <;> simp [finiteVolumeActiveModeProjection, hi]

@[simp] theorem finiteVolumeActiveModeProjection_white {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) :
    finiteVolumeActiveModeProjection S (whiteVector i) = if i ∈ S then whiteVector i else 0 := by
  by_cases hi : i ∈ S <;> simp [finiteVolumeActiveModeProjection, hi]

/-- Restricting to the upper cutoff and then to its lower cutoff
is exactly the lower-cutoff field substitution. -/
theorem finiteVolumeActiveModeProjection_comp {n : ℕ}
    (S T : Finset (Fin n)) (hTS : T ⊆ S) :
    (finiteVolumeActiveModeProjection T).comp (finiteVolumeActiveModeProjection S) =
      finiteVolumeActiveModeProjection T := by
  have hblack (i : Fin n) :
      finiteVolumeActiveModeProjection T (finiteVolumeActiveModeProjection S (blackVector i)) =
        finiteVolumeActiveModeProjection T (blackVector i) := by
    by_cases hi : i ∈ S
    · simp [hi]
    · have hnot : i ∉ T := fun ht => hi (hTS ht)
      simp [hi, hnot]
  have hwhite (i : Fin n) :
      finiteVolumeActiveModeProjection T (finiteVolumeActiveModeProjection S (whiteVector i)) =
        finiteVolumeActiveModeProjection T (whiteVector i) := by
    by_cases hi : i ∈ S
    · simp [hi]
    · have hnot : i ∉ T := fun ht => hi (hTS ht)
      simp [hi, hnot]
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have he : (Pi.basisFun ℂ (Fin (2 * n))) i = blackVector j := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he]
    exact hblack j
  · let j : Fin n := ⟨i.val - n, by omega⟩
    have he : (⟨n + j.val, by omega⟩ : Fin (2 * n)) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    rw [Pi.basisFun_apply, ← he]
    exact hwhite j

/-- A covariance supported in the active mode indices has exactly the
same normalized expectation after the active-mode projection. This
applies to a diagonal finite shell with zero multiplier on the modes
dropped by the projection. -/
theorem finiteVolumeActiveModeProjection_gaussian {n : ℕ}
    (S : Finset (Fin n)) (C : Matrix (Fin n) (Fin n) ℂ)
    (hrow : ∀ i, i ∉ S → ∀ j, C i j = 0)
    (hcol : ∀ j, j ∉ S → ∀ i, C i j = 0)
    (Z : Algebra n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) Z) =
      gaussianCovarianceFunctional C Z := by
  let U : Fin n → Fin n → ℂ := fun i => if i ∈ S then Pi.single i 1 else 0
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, U i a * C a b * U j b) = C := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [U, hi, hj, Pi.single_apply, ite_mul, mul_ite, eq_comm]
    · simp [U, hi, hj, hcol j hj i]
    · simp [U, hi, hj, hrow i hi j]
    · simp [U, hi, hj, hrow i hi j]
  have h := firstStepGaussianLinearFunctional_naturality C U U
  rw [hC] at h
  exact LinearMap.congr_fun h Z

/-- Specialization to the shell matrix of Fourier multipliers. -/
theorem finiteVolumeActiveModeProjection_diagonal {n : ℕ}
    (S : Finset (Fin n)) (g : Fin n → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (Z : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) Z) =
      gaussianCovarianceFunctional (Matrix.diagonal g) Z := by
  apply finiteVolumeActiveModeProjection_gaussian
  · intro i hi j
    by_cases h : i = j
    · subst j
      simp [hg i hi]
    · simp [Matrix.diagonal_apply, h]
  · intro j hj i
    by_cases h : i = j
    · subst i
      simp [hg j hj]
    · simp [Matrix.diagonal_apply, h]

/-- The projection on noise fields used in finite class descent agrees
with the full normalized Gaussian functional for a supported diagonal
covariance. This leaves the retained-field map arbitrary. -/
theorem finiteVolumeShellMoment_diagonal_project_noise {n d : ℕ}
    (S : Finset (Fin n)) (g : Fin n → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (F : Algebra n) :
    finiteVolumeShellMoment (Matrix.diagonal g) (finiteVolumeActiveModeProjection S) ψ F =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ F := by
  let P := finiteVolumeActiveModeProjection S
  have h : P.prod ψ = (P.prodMap LinearMap.id).comp (LinearMap.id.prod ψ) := by
    apply LinearMap.ext
    intro v
    rfl
  change finiteVolumeShellMoment (Matrix.diagonal g) P ψ F = _
  unfold finiteVolumeShellMoment
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  simpa using externalCovarianceFunctional_naturality_of_invariant (Matrix.diagonal g) P
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (finiteVolumeActiveModeProjection_diagonal S g hg)
    (ExteriorAlgebra.map (LinearMap.id.prod ψ) F)

/-- The finite modes of the adapted upper cutoff used in a shell
step. The same set includes all allowed modes of the integrated
covariance and all surviving modes at the lower cutoff. -/
@[expose] noncomputable def finiteVolumeAdaptedActiveModes {n : ℕ}
    (D : AdaptedInfraredCutoffData) (k : ℕ) (q : Fin n → ℝ × ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => momentumNorm (D.A (q i)) ≤ 2 * infraredScale D.shell k)

/-- The actual normalized full or reference quotient sampled on any
finite Fourier grid uses only the active modes of the source cutoff. -/
theorem finiteVolumeShellMoment_adapted_project_noise {n d : ℕ}
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (w : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (a : Fin 2 → ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (F : Algebra n) :
    let S := finiteVolumeAdaptedActiveModes D k q
    let g := fun i => jetWickAdaptedRunningMultiplier D k (w i) (a (w i)) Z c reference (q i)
    finiteVolumeShellMoment (Matrix.diagonal g) (finiteVolumeActiveModeProjection S) ψ F =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ F := by
  classical
  dsimp only
  apply finiteVolumeShellMoment_diagonal_project_noise
  intro i hi
  have hq : ¬ momentumNorm (D.A (q i)) ≤ 2 * infraredScale D.shell k := by
    simpa [finiteVolumeAdaptedActiveModes] using hi
  by_contra hg
  exact hq ((jetWickAdaptedRunningMultiplier_support D k (w i) (a (w i)) Z c reference
    (Function.mem_support.mpr hg)).2)

/-- The finite Fourier modes remaining after a shell lie in its
upper cutoff. -/
theorem finiteVolumeAdaptedActiveModes_succ_subset {n : ℕ}
    (D : AdaptedInfraredCutoffData) (k : ℕ) (q : Fin n → ℝ × ℝ) :
    finiteVolumeAdaptedActiveModes D (k + 1) q ⊆ finiteVolumeAdaptedActiveModes D k q := by
  classical
  intro i hi
  have h : momentumNorm (D.A (q i)) ≤ 2 * infraredScale D.shell (k + 1) := by
    simpa [finiteVolumeAdaptedActiveModes] using hi
  have hle := h.trans (mul_le_mul_of_nonneg_left
    (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ k)) (by norm_num))
  simpa [finiteVolumeAdaptedActiveModes] using hle

/-- On the actual adapted finite diagonal covariances, the connected
class recursion agrees with the unrestricted normalized integration
of the noise and the rescaling of precisely the surviving fields. -/
theorem finiteVolumeAdaptedModeClassHistory_eq_actual {n : ℕ}
    (D : AdaptedInfraredCutoffData) (w : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (a : ℕ → Fin 2 → ℝ × ℝ → ℂ) (Z c τ : ℕ → ℂ) (reference : Bool)
    (A : ℕ → Algebra n) (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra n) (j : ℕ) :
    let P := fun k => finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D k q)
    let C := fun k => Matrix.diagonal
      (fun i => jetWickAdaptedRunningMultiplier D k (w i) (a k (w i)) (Z k) (c k) reference (q i))
    let ψ := fun k => τ k • P (k + 1)
    let ξ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := fun _ => LinearMap.id
    finiteVolumeModeClassConnected (P j)
        (finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀) j) =
      Quotient.mk _ (finiteVolumeConnectedInteraction
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j)) := by
  dsimp only
  let P := fun k => finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D k q)
  let C := fun k => Matrix.diagonal
    (fun i => jetWickAdaptedRunningMultiplier D k (w i) (a k (w i)) (Z k) (c k) reference (q i))
  let ψ := fun k => τ k • P (k + 1)
  let ξ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := fun _ => LinearMap.id
  change finiteVolumeModeClassConnected (P j)
        (finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀) j) =
      Quotient.mk _ (finiteVolumeConnectedInteraction
        (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j))
  rw [finiteVolumeModeClassHistory_connected_eq_actual]
  have hψ (k : ℕ) : (ψ k).comp (P k) = ψ k := by
    have hp : (P (k + 1)).comp (P k) = P (k + 1) :=
      finiteVolumeActiveModeProjection_comp _ _ (finiteVolumeAdaptedActiveModes_succ_subset D k q)
    apply LinearMap.ext
    intro v
    exact congrArg (fun Q : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n => τ k • Q v) hp
  have h (k : ℕ) :
      finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k)) ψ A Z₀ k =
        finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [finiteVolumeNormalizedPartitionHistory, ih, finiteVolumeNormalizedPartitionStep]
      have hm (F : Algebra n) :
          finiteVolumeShellMoment (C k) ((ξ k).comp (P k)) (ψ k) F =
            finiteVolumeShellMoment (C k) (ξ k) (ψ k) F := by
        simpa only [ξ, LinearMap.id_comp, C, P] using
          finiteVolumeShellMoment_adapted_project_noise D k w q (a k) (Z k) (c k) reference (ψ k) F
      rw [hm]
  simp_rw [hψ, h]

end TiltedIsing.Impl.RG
