-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalancedHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Exact restriction of the normalized grid history to its retained modes -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem finiteVolumeShellMoment_comp_retained
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (F : Algebra n) :
    finiteVolumeShellMoment C LinearMap.id (P.comp ψ) F =
      ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id ψ F) := by
  have h : LinearMap.id.prod (P.comp ψ) =
      (LinearMap.id.prodMap P).comp (LinearMap.id.prod ψ) := by
    ext x <;> rfl
  unfold finiteVolumeShellMoment
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    externalCovarianceFunctional_naturality_of_invariant C LinearMap.id P (by simp)]

/-- Retaining only the actual successor cutoff is the exterior
projection of the full normalized finite history. The eliminated
modes cannot feed back through either the Gaussian shell or later
retained fields. The scalar normalization is invariant under each
projection (§5.4.1 [`sec:infrared-scales`]). -/
theorem finiteVolumeAdaptedNormalizedPartitionHistory_eq_map_full
    {d : ℕ} (D : AdaptedInfraredCutoffData) (q : Fin d → ℝ × ℝ)
    (g : ℕ → Fin d → ℂ)
    (hg : ∀ k i, i ∉ finiteVolumeAdaptedActiveModes D k q → g k i = 0)
    (t : ℕ → ℂ)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) (j : ℕ) :
    let P k := finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D k q)
    let C k := Matrix.diagonal (g k)
    let full : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun k => t k • LinearMap.id
    let keep k := t k • P (k + 1)
    finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) keep A
        (ExteriorAlgebra.map (P 0) Z₀) j =
      ExteriorAlgebra.map (P j) (finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
        full A Z₀ j) := by
  intro P C full keep
  let ξ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun _ => LinearMap.id
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [finiteVolumeNormalizedPartitionHistory, ih]
    let X := finiteVolumeNormalizedPartitionHistory C ξ full A Z₀ j
    have hcomp : (keep j).comp (P j) = keep j := by
      have hp := finiteVolumeActiveModeProjection_comp _ _
        (finiteVolumeAdaptedActiveModes_succ_subset D j q)
      exact congrArg (fun Q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d => t j • Q) hp
    have hkeep : (P (j + 1)).comp (full j) = keep j := by
      ext x
      simp [full, keep]
    have hnoise (Y : Algebra d) :
        finiteVolumeShellMoment (C j) (P j) (keep j) Y =
          finiteVolumeShellMoment (C j) LinearMap.id (keep j) Y :=
      finiteVolumeShellMoment_diagonal_project_noise _ _ (hg j) (keep j) Y
    have hmoment :
        finiteVolumeShellMoment (C j) LinearMap.id (keep j)
          (ExteriorAlgebra.map (P j) X * IsNilpotent.exp (A j)) =
        finiteVolumeShellMoment (C j) LinearMap.id (keep j) (X * IsNilpotent.exp (A j)) := by
      have hproj (Y : Algebra d) :
          finiteVolumeShellMoment (C j) LinearMap.id (keep j) (ExteriorAlgebra.map (P j) Y) =
            finiteVolumeShellMoment (C j) LinearMap.id (keep j) Y := by
        rw [← finiteVolumeShellMoment_restrict, hcomp, LinearMap.id_comp, hnoise]
      rw [← hproj (ExteriorAlgebra.map (P j) X * IsNilpotent.exp (A j)), map_mul, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map]
      have hP : (P j).comp (P j) = P j :=
        finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
      rw [hP, ← map_mul, hproj]
    change finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (keep j) (A j)
        (ExteriorAlgebra.map (P j) X) = ExteriorAlgebra.map (P (j + 1))
          (finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (full j) (A j) X)
    unfold finiteVolumeNormalizedPartitionStep
    dsimp only
    rw [hmoment, ← hkeep, finiteVolumeShellMoment_comp_retained,
      grassmannScalarPart_exteriorMap, map_smul]

/-- The connected chart history represents the actual finite partition
with precisely the successor cutoff retained. The correction and seed are
the literal readouts of the same quotient charts as the signed series. -/
theorem finiteVolumeAdaptedNormalizedPartitionHistory_connected_eq_gridCharts_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ j w q, g j w q ≠ 0 → momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j)
    (κ ρ : ℝ) (cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hcΓ : ∀ j, 0 < cΓ j)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ)
    (hA : ∀ j, FiniteVolumeJetChart.Balanced (A j))
    (hU₀ : FiniteVolumeJetChart.Balanced U₀) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let s := infraredScale D.shell
    let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let P j := finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D j q)
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let full : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
    let T j := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j) (full j)
      (read j (U j + A j)) r)
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    let physical := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun j => t j • P (j + 1)) (fun j => read j (A j))
      (ExteriorAlgebra.map (P 0) (IsNilpotent.exp (read 0 U₀)))
    ∀ j ≤ last,
      physical j = ExteriorAlgebra.map (P j) (IsNilpotent.exp (read j (U j))) ∧
      (Quotient.mk _ (finiteVolumeConnectedInteraction (physical j)) : FiniteVolumeModeClass (P j)) =
        Quotient.mk _ (read j (U j)) := by
  intro τ q s hs read P C full U T vacuum hT hv physical j hj
  have h := finiteVolumeNormalizedPartitionHistory_eq_gridCharts_of_balanced_inputs_and_summable
    Γ D.shell.p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ (infraredScale_succ D.shell)
    ζ t ht A U₀ hA hU₀ last hT hv
  have hgs (k : ℕ) (i : Fin d) (hi : i ∉ finiteVolumeAdaptedActiveModes D k q) :
      g k (grid i).1 (q i) = 0 := by
    by_contra hn
    exact hi (by simpa [finiteVolumeAdaptedActiveModes] using hg k (grid i).1 (q i) hn)
  have hproj := finiteVolumeAdaptedNormalizedPartitionHistory_eq_map_full D q
    (fun k i => g k (grid i).1 (q i)) hgs t (fun k => read k (A k))
    (IsNilpotent.exp (read 0 U₀)) j
  change physical j = ExteriorAlgebra.map (P j)
    (finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) full
      (fun k => read k (A k)) (IsNilpotent.exp (read 0 U₀)) j) at hproj
  rw [h.1 j hj] at hproj
  refine ⟨hproj, ?_⟩
  rw [hproj, ← finiteVolumeConnectedInteraction_map]
  have hn := finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p τ grid
    κ ρ (s j) (U j)
    (finiteVolumeBBFGridChartHistory_balanced Γ d τ g κ ρ s cΓ hρ hs ζ A U₀ hA hU₀ j)
  rw [finiteVolumeConnectedInteraction_nilpotentExp _ hn]
  apply Quotient.sound
  change ExteriorAlgebra.map (P j) (ExteriorAlgebra.map (P j) (read j (U j))) =
    ExteriorAlgebra.map (P j) (read j (U j))
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]

end TiltedIsing.Impl.RG
