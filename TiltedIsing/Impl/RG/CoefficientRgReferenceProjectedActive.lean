-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Restriction of full finite shell histories to the active modes -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem referenceFinitePartitionStep_map
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ Q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (A Z : Algebra d) :
    ExteriorAlgebra.map Q (finiteVolumeNormalizedPartitionStep C ξ ψ A Z) =
      finiteVolumeNormalizedPartitionStep C ξ (Q.comp ψ) A Z := by
  have hs (F : Algebra d) :
      ExteriorAlgebra.map Q (finiteVolumeShellMoment C ξ ψ F) =
        finiteVolumeShellMoment C ξ (Q.comp ψ) F := by
    have h : ξ.prod (Q.comp ψ) = (LinearMap.id.prodMap Q).comp (ξ.prod ψ) := by
      apply LinearMap.ext
      intro u
      rfl
    unfold finiteVolumeShellMoment
    rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    exact (externalCovarianceFunctional_naturality_of_invariant C LinearMap.id Q
      (by simp) _).symm
  simp only [finiteVolumeNormalizedPartitionStep, map_smul, ← hs, grassmannScalarPart_exteriorMap]

/-- Projecting the full normalized history at the last scale gives
the same partition as imposing the active modes at every shell.
The diagonal covariance and the retained substitution use only the
active input modes, and the scalar normalization is preserved by
projection (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceFiniteHistory_restrict_eq_of_supported
    {d : ℕ} (S : ℕ → Finset (Fin d)) (hS : ∀ j, S (j + 1) ⊆ S j)
    (g : ℕ → Fin d → ℂ) (hg : ∀ j i, i ∉ S j → g j i = 0)
    (t : ℕ → ℂ) (A : ℕ → Algebra d) (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d) :
    let P j := finiteVolumeActiveModeProjection (S j)
    let C j := Matrix.diagonal (g j)
    let ξ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun _ => LinearMap.id
    let ψ j := t j • ξ j
    let full := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let active := finiteVolumeNormalizedPartitionHistory C ξ
      (fun j => t j • P (j + 1)) A (ExteriorAlgebra.map (P 0) Z₀)
    ∀ j, ExteriorAlgebra.map (P j) (full j) = active j := by
  intro P C ξ ψ full active j
  induction j with
  | zero => rfl
  | succ j ih =>
    let ψ' := t j • P (j + 1)
    have hfull : (P (j + 1)).comp (ψ j) = ψ' := by
      ext u
      simp [ψ, ψ', ξ]
    have hkeep : ψ'.comp (P j) = ψ' := by
      have h := finiteVolumeActiveModeProjection_comp (S j) (S (j + 1)) (hS j)
      change (P (j + 1)).comp (P j) = P (j + 1) at h
      exact (LinearMap.smul_comp _ _ _).trans (congrArg (t j • ·) h)
    have hproj : (P j).comp (P j) = P j :=
      finiteVolumeActiveModeProjection_comp _ _ (by rfl)
    have hactive : ExteriorAlgebra.map (P j) (active j) = active j := by
      rw [← ih, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hproj]
    change ExteriorAlgebra.map (P (j + 1))
      (finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (ψ j) (A j) (full j)) =
      finiteVolumeNormalizedPartitionStep (C j) LinearMap.id ψ' (A j) (active j)
    rw [referenceFinitePartitionStep_map, hfull]
    have h := finiteVolumeNormalizedPartitionStep_eq_of_restriction
      (C j) (P j) (P j) LinearMap.id ψ' (hA j) (hA j) rfl (ih.trans hactive.symm)
    rw [LinearMap.id_comp, hkeep] at h
    have hnoise (F : Algebra d) :
        finiteVolumeShellMoment (C j) (P j) ψ' F =
          finiteVolumeShellMoment (C j) LinearMap.id ψ' F :=
      finiteVolumeShellMoment_diagonal_project_noise (S j) (g j) (hg j) ψ' F
    simpa only [finiteVolumeNormalizedPartitionStep, hnoise] using h

/-- The full shifted-grid partition and the actual adapted active
partition have the same normalized restriction. Shell support gives
the covariance hypothesis at the actual shifted momentum
(Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceFiniteGridHistory_restrict_eq_of_shellBounds
    (D : AdaptedInfraredCutoffData)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ : ℝ) (c₁ cΓ : ℕ → ℝ)
    (hg : ∀ k, SourceRGShellBounds D k κ (c₁ k) (cΓ k) (g k))
    (t : ℕ → ℂ) (A : ℕ → Algebra d) (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d) :
    let q := finiteVolumeBBFGridMomentum Γ τ ∘ grid
    let P j := finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D j q)
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let ξ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun _ => LinearMap.id
    let full := finiteVolumeNormalizedPartitionHistory C ξ (fun j => t j • ξ j) A Z₀
    let active := finiteVolumeNormalizedPartitionHistory C ξ
      (fun j => t j • P (j + 1)) A (ExteriorAlgebra.map (P 0) Z₀)
    ∀ j, ExteriorAlgebra.map (P j) (full j) = active j := by
  intro q P C ξ full active
  have hsupport (j : ℕ) (i : Fin d) (hi : i ∉ finiteVolumeAdaptedActiveModes D j q) :
      g j (grid i).1 (q i) = 0 := by
    by_contra h
    apply hi
    have hs := ((hg j).1.1 (grid i).1 (Function.mem_support.mpr h)).2
    simpa [finiteVolumeAdaptedActiveModes] using hs
  exact coefficientRgReferenceFiniteHistory_restrict_eq_of_supported
    (fun j => finiteVolumeAdaptedActiveModes D j q)
    (fun j => finiteVolumeAdaptedActiveModes_succ_subset D j q)
    (fun j i => g j (grid i).1 (q i)) hsupport t A hA Z₀

end TiltedIsing.Impl.RG
