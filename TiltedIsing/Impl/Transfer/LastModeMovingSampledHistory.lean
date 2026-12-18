-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingActiveChartFactorization
public import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Sampled representatives of the stopped moving history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the one-shell series, project to alternating coefficients, then
add the difference of the sampled and raw outgoing bulk charts. The
shift is interpreted in the output units of the shell. -/
@[expose] noncomputable def lastModeSampledChartHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (ζ : ℕ → ℂ) (A shift : ℕ → FiniteVolumeJetChart Γ)
    (U₀ : FiniteVolumeJetChart Γ) : ℕ → FiniteVolumeJetChart Γ
  | 0 => U₀
  | j + 1 =>
    witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
      (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j) (ζ j)
        (lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀ j + A j) r) +
      shift j

set_option backward.isDefEq.respectTransparency false in
/-- The sampled chart supplies every projected unmarked step and its
connected vacuum coefficient to the same finite shell history. The
outgoing shift cancels on the next active fields (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
-/
theorem lastMode_sampledChartHistory_activeSteps_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A shift : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (J : ℕ)
    (active : ℕ → Finset (Fin d)) (actualCorrection : ℕ → Algebra d)
    (hactive : ∀ j < J, active (j + 1) ⊆ active j)
    (hnil : ∀ j < J, IsNilpotent (actualCorrection j))
    (hU₀ : WitnessGridChartBalanced U₀)
    (hA : ∀ j < J, WitnessGridChartBalanced (A j))
    (hshift : ∀ j < J, WitnessGridChartBalanced (shift j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let eigen j i := g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
    let C j := Matrix.diagonal (eigen j)
    let read j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀
    let order j r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j) r
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (t j • LinearMap.id) (read j (U j + A j)) r)
    (∀ j < J, ∀ i, i ∉ active j → eigen j i = 0) →
    (∀ j < J, Summable (fun r => ‖order j r‖)) →
    (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    (∀ j < J, E j (actualCorrection j) = E j (read j (A j))) →
    let Y j := IsNilpotent.exp (read j (U j))
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
    ∀ j < J, finiteVolumeShellMoment (C j) LinearMap.id
        (t j • finiteVolumeActiveModeProjection (active (j + 1)))
        (E j (Y j * IsNilpotent.exp (actualCorrection j))) =
      Complex.exp (∑' r, vacuum j r) • E (j + 1) (Y (j + 1)) := by
  intro τ hτ eigen C read E U order vacuum hg horder hvac hzero hcorr Y
  let raw j : FiniteVolumeJetChart Γ := ∑' r, order j r
  let alt j := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) (raw j)
  have hnext (j : ℕ) : U (j + 1) = alt j + shift j := rfl
  have hraw (j : ℕ) (hj : j < J) (hU : WitnessGridChartBalanced (U j)) :
      WitnessGridChartBalanced (raw j) :=
    witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
      (ζ j) (U j + A j) (hU.add (hA j hj)) (horder j hj).of_norm
  have hbal (j : ℕ) (hj : j ≤ J) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      rw [hnext]
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ
        (half_pos (hs j)) _ (hraw j hj' (ih hj'.le))).add (hshift j hj')
  refine ⟨hbal, ?_⟩
  intro j hj
  let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2) (raw j)
  let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
  have hW := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j / 2)
    hρ (half_pos (hs j)) _ (hraw j hj (hbal j hj.le))).2
  have hU := witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
    hρ (hs j) _ (hbal j hj.le)
  have hAj := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
    hρ (hs j) _ (hA j hj)).2
  have h := finiteVolumeNormalizedPartitionStep_eq_gridChart_of_summable Γ p θ hθ (g j)
    grid site κ ρ (s j) (cΓ j) hρ (hs j) (hcΓ j) (ζ j) (t j) (ht j) (U j + A j)
    ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) _).mp
      ((hbal j hj.le).add (hA j hj))) (horder j hj) (hvac j hj) hW
  let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
  let R := finiteVolumeShellMoment (C j) LinearMap.id (f j)
    (IsNilpotent.exp (read j (U j + A j)))
  change grassmannScalarPart d R = Complex.exp (∑' r, vacuum j r) ∧
    finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (f j) 0
      (IsNilpotent.exp (read j (U j + A j))) = IsNilpotent.exp W at h
  have hnorm : (grassmannScalarPart d R)⁻¹ • R = IsNilpotent.exp W := by
    simpa only [finiteVolumeNormalizedPartitionStep, IsNilpotent.exp_zero, mul_one] using h.2
  have hR : R = Complex.exp (∑' r, vacuum j r) • IsNilpotent.exp W := by
    rw [← hnorm, h.1, smul_inv_smul₀ (Complex.exp_ne_zero _)]
  have hreadAlt : read (j + 1) (alt j) = W := by
    dsimp only [read]
    rw [hhalf]
    exact witnessGridChartAlternating_polynomial_eq Γ p θ hθ grid κ ρ (s j / 2) hρ
      (half_pos (hs j)) (raw j)
      ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j / 2) hρ
        (half_pos (hs j)) _).mp (hraw j hj (hbal j hj.le))) hτ
  have hreadNext : E (j + 1) (read (j + 1) (U (j + 1))) = E (j + 1) W := by
    rw [hnext, show read (j + 1) (alt j + shift j) =
      read (j + 1) (alt j) + read (j + 1) (shift j) from
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s (j + 1)) _ _,
      map_add, hreadAlt, hzero j hj, add_zero]
  have hnilNext := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s (j + 1))
    hρ (hs (j + 1)) _ (hbal (j + 1) (Nat.succ_le_of_lt hj))).2
  have hexp : IsNilpotent.exp (read j (U j + A j)) =
      Y j * IsNilpotent.exp (read j (A j)) := by
    rw [show read j (U j + A j) = read j (U j) + read j (A j) from
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _]
    exact IsNilpotent.exp_add_of_commute (GrassmannEven.commute hU.1 _) hU.2 hAj
  change finiteVolumeShellMoment (C j) LinearMap.id P (E j (Y j * IsNilpotent.exp (actualCorrection j))) =
    Complex.exp (∑' r, vacuum j r) • E (j + 1) (Y (j + 1))
  calc
    _ = E (j + 1) R := by
      rw [show E (j + 1) R = finiteVolumeShellMoment (C j) LinearMap.id P
          (E j (IsNilpotent.exp (read j (U j + A j)))) from
        projectedShellMoment_eq_of_subset _ _ (hactive j hj) _ (hg j hj) _ _,
        hexp, map_mul, map_mul, IsNilpotent.map_exp (hnil j hj),
        IsNilpotent.map_exp hAj, hcorr j hj]
    _ = _ := by
      rw [hR, map_smul]
      congr 1
      change E (j + 1) (IsNilpotent.exp W) =
        E (j + 1) (IsNilpotent.exp (read (j + 1) (U (j + 1))))
      rw [IsNilpotent.map_exp hW, IsNilpotent.map_exp hnilNext, hreadNext]

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the outgoing representative after each physical shell
preserves the exact stopped moment and its vacuum factors. The shift
vanishes on the output active fields, as for the sampled-minus-raw
difference in the trim. The scalar used at shell `j` comes from
the shifted input actually used at that shell (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedShellHistory_factorization_of_sampledCharts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A shift : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (J : ℕ)
    (active : ℕ → Finset (Fin d)) (v : Fin d → ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace n)
    (actualCorrection : ℕ → Algebra d) (initial : Algebra d)
    (hactive : ∀ j < J, active (j + 1) ⊆ active j)
    (hv : ∀ i, i ∉ active J → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection (active J)) = ψ)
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
    E 0 initial = E 0 (IsNilpotent.exp (read 0 U₀)) →
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
      (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f actualCorrection initial J) =
      Complex.exp (∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
        finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (IsNilpotent.exp (read J (U J))) := by
  intro τ hτ eigen C f read E U order vacuum hg horder hvac hzero hcorr hinit
  obtain ⟨hbal, hsteps⟩ := lastMode_sampledChartHistory_activeSteps_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A shift U₀ J
    active actualCorrection hactive hnil hU₀ hA hshift hτ hg horder hvac hzero hcorr
  refine ⟨hbal, ?_⟩
  exact lastMode_selectedShellHistory_factorization_of_activeSteps active eigen t v ψ
    actualCorrection initial (fun j => IsNilpotent.exp (read j (U j)))
    (fun j => ∑' r, vacuum j r) J hactive hg hv hψ hinit hsteps

end TiltedIsing.Impl.Transfer
