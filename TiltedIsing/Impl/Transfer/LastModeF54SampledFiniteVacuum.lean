-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # The retained finite partition with its ultraviolet and sampled shell vacua -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Starting with the compensated logarithm and its ultraviolet scalar, each
finite integration retains the exponential of the sampled chart on its active
fields. The unnormalized history includes every vacuum increment from the same
input and correction as the field integration. Its scalar is this same
exponential at every step, including at the seed (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The active-field identity for the seed is the one from the signed ultraviolet
comparison. -/
theorem lastMode_sampledFiniteVacuum_of_compensatedSeed
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A shift : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (J : ℕ)
    (active : ℕ → Finset (Fin d))
    (actualCorrection : ℕ → Algebra d) (initialLog : Algebra d) (uvLog : ℂ)
    (hactive : ∀ j < J, active (j + 1) ⊆ active j)
    (hnil : ∀ j < J, IsNilpotent (actualCorrection j))
    (hU₀ : WitnessGridChartBalanced U₀)
    (hA : ∀ j < J, WitnessGridChartBalanced (A j))
    (hshift : ∀ j < J, WitnessGridChartBalanced (shift j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let eigen j i := g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
    let C j := Matrix.diagonal (eigen j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let read j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀
    let order j r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j) r
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (read j (U j + A j)) r)
    (∀ j < J, ∀ i, i ∉ active j → eigen j i = 0) →
    (∀ j < J, Summable (fun r => ‖order j r‖)) →
    (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    (∀ j < J, E j (actualCorrection j) = E j (read j (A j))) →
    E 0 (NormedSpace.exp initialLog) = E 0 (IsNilpotent.exp (read 0 U₀)) →
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f actualCorrection
      (NormedSpace.exp (uvLog • 1 + initialLog))
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
    ∀ j ≤ J,
      E j (history j) =
        Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vacuum k r) •
          E j (IsNilpotent.exp (read j (U j))) ∧
      grassmannScalarPart d (history j) =
        Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vacuum k r) := by
  intro τ hτ eigen C f read E U order vacuum hg horder hvac hzero hcorr hinit history
  obtain ⟨hbalanced, hsteps⟩ := lastMode_sampledChartHistory_activeSteps_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A shift U₀ J
    active actualCorrection hactive hnil hU₀ hA hshift hτ hg horder hvac hzero hcorr
  have hseed :
      E 0 (NormedSpace.exp (uvLog • (1 : Algebra d) + initialLog)) =
        Complex.exp uvLog • E 0 (IsNilpotent.exp (read 0 U₀)) := by
    have hcomm : Commute (uvLog • (1 : Algebra d)) initialLog := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes uvLog initialLog
    have hscalar : NormedSpace.exp (uvLog • (1 : Algebra d)) =
        Complex.exp uvLog • (1 : Algebra d) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
    let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [NormedSpace.exp_add_of_commute hcomm, hscalar, smul_mul_assoc, one_mul,
      map_smul, hinit]
  have hprefix := lastMode_unmarkedShellHistory_eq_of_activeSteps active eigen t actualCorrection
    (NormedSpace.exp (uvLog • (1 : Algebra d) + initialLog))
    (fun j => IsNilpotent.exp (read j (U j))) uvLog (fun k => ∑' r, vacuum k r) J
    hactive hg hseed hsteps
  refine ⟨hbalanced, fun j hj => ⟨hprefix j hj, ?_⟩⟩
  have hnilChart : IsNilpotent (read j (U j)) :=
    (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
      hρ (hs j) _ (hbalanced j hj)).2
  have hscalar : grassmannScalarPart d (IsNilpotent.exp (read j (U j))) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp (read j (U j))) = 1
    rw [IsNilpotent.map_exp hnilChart, isNilpotent_iff_eq_zero.mp
      (hnilChart.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)),
      IsNilpotent.exp_zero]
  have h := congrArg (grassmannScalarPart d) (hprefix j hj)
  simpa only [E, grassmannScalarPart_exteriorMap, map_smul, smul_eq_mul, hscalar, mul_one] using h

end TiltedIsing.Impl.Transfer
