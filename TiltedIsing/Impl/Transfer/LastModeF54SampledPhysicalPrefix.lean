-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
public import TiltedIsing.Impl.Transfer.LastModeF54SampledFiniteVacuum
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # The finite retained partition with the sampled normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The finite integration in outgoing fields uses the same covariance,
field change and kinetic counterterm as the sampled matched history.
At every scale the retained physical polynomial is the exponential of
the sampled chart multiplied by the accumulated vacuum factor. The seed
is the compensated ultraviolet exponent on the same signed grid
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledPhysicalPrefix_of_summable
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ cGram : ℝ) (hρ : 0 < ρ) (hGram : 0 < cGram)
    (U₀ : FiniteVolumeJetChart Γ) (hU₀ : WitnessGridChartBalanced U₀)
    (shift : ℕ → FiniteVolumeJetChart Γ) (J : ℕ)
    (hshift : ∀ j < J, WitnessGridChartBalanced (shift j))
    (initialLog : Algebra d) (uvLog : ℂ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, 0 < R.Z j) →
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let t j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let s := infraredScale D.shell
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let cut j i := adaptedInfraredCutoff D j (q i)
    let active j := Finset.univ.filter (fun i : Fin d => cut j i ≠ 0)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1))
            ((R.z (j + 1) : ℂ) / ζ j))
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if cut (j + 1) i = 0 then 0
          else -((R.z (j + 1) : ℂ) / ζ j) * linearDispersion D.shell (grid i).1 (q i))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j)
      κ ρ (s j) cGram hρ (hs j) (ζ j) (U j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    E 0 (NormedSpace.exp initialLog) = E 0 (IsNilpotent.exp (read 0 U₀)) →
    let history := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic
      (NormedSpace.exp (uvLog • 1 + initialLog))
    ∀ j ≤ J,
      E j (history j) =
        Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vacuum k r) •
          E j (IsNilpotent.exp (read j (U j))) ∧
      grassmannScalarPart d (history j) =
        Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vacuum k r) := by
  intro R hZ Dh g ζ t τ hτ s hs q cut active E A kinetic U read cov f vacuum
    hOrder hVac hZero hInit history
  have ht (j : ℕ) : (t j) ^ 2 = (ζ j)⁻¹ := by
    rw [show ζ j = _ from lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j, inv_div]
    change (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ _).le), Complex.ofReal_div]
  have hactive (j : ℕ) (_ : j < J) : active (j + 1) ⊆ active j := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
      (Finset.mem_filter.mp hi).2 (adaptedCutoff_eq_zero_at_succ D j (q i) he)⟩
  have hg (j : ℕ) (_ : j < J) (i : Fin d) (hi : i ∉ active j) : g j (grid i).1 (q i) = 0 := by
    have hcut : cut j i = 0 := by simpa [active] using hi
    cases j with
    | zero =>
      change criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false (grid i).1 (q i) = 0
      rw [criticalMatchingShell_halfCutoff]
      simp [adaptedInfraredShellCutoff, show adaptedInfraredCutoff D 0 (q i) = 0 from hcut,
        show adaptedInfraredCutoff D 1 (q i) = 0 from adaptedCutoff_eq_zero_at_succ D 0 (q i) hcut]
    | succ j =>
      change criticalAbsorbedShell Dh j _ _ false _ _ = _
      rw [criticalAbsorbedShell_halfCutoff]
      simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff,
        show adaptedInfraredCutoff D (j + 1) (q i) = 0 from hcut,
        show adaptedInfraredCutoff D (j + 2) (q i) = 0 from
          adaptedCutoff_eq_zero_at_succ D (j + 1) (q i) hcut]
  have hnil (j : ℕ) (_ : j < J) : IsNilpotent (kinetic j) := by
    cases j with
    | zero => exact ⟨1, by simp [kinetic]⟩
    | succ j => exact ⟨_, bilinearForm_pow_eq_zero _⟩
  have hcorr (j : ℕ) : WitnessGridChartBalanced (A j) ∧ E j (kinetic j) = E j (read j (A j)) := by
    cases j with
    | zero =>
      refine ⟨by simp [A, WitnessGridChartBalanced], ?_⟩
      have he := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
      have hzero : read 0 0 = 0 := by
        change read 0 (0 + 0) = read 0 0 + read 0 0 at he
        rw [zero_add] at he
        exact (add_left_cancel (show read 0 0 + 0 = read 0 0 + read 0 0 by
          rw [add_zero, ← he])).symm
      change E 0 0 = E 0 (read 0 0)
      rw [hzero]
    | succ j =>
      let a := (R.z (j + 1) : ℂ) / ζ j
      let K := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) a
      obtain ⟨hb, _, he⟩ :=
        lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) a
      refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1)) K hb, ?_⟩
      have halt := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
        (s (j + 1)) hρ (hs (j + 1)) K
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ (hs (j + 1)) K).mp hb) hτ
      dsimp only [A, read]
      rw [halt]
      exact he.symm
  exact (lastMode_sampledFiniteVacuum_of_compensatedSeed Γ D.shell.p θ hθ grid site g κ ρ
    s (fun _ => cGram) hρ hs (fun _ => hGram) (infraredScale_succ D.shell) ζ t ht A shift U₀ J
    active kinetic initialLog uvLog hactive hnil hU₀ (fun j _ => (hcorr j).1) hshift hτ
    hg hOrder hVac hZero (fun j _ => (hcorr j).2) hInit).2

end TiltedIsing.Impl.Transfer
