-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # The physical numbered shell carrier on the shared shifted grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Read the sampled shell carrier from the exact cutoff support,
causal multipliers and history of scalar changes. The bare annulus is
shell zero and has zero kinetic correction. Each following shell uses
the prescribed change in slope in the incoming units of that shell
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def hmsosSampledShell_physicalGrid
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    HmsosCanonicalSampledShells d := by
  classical
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
  exact {
    active j := coefficientRgRetainedCutoffModes D j q
    eigenvalue j i := g j (grid i).1 (q i)
    fieldScale j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    kinetic
      | 0 => 0
      | j + 1 => Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i) }

/-- Every shell of the physical sampled carrier contracts only modes
in its incoming cutoff and leaves a subset of those modes. No
nonvanishing test on an eigenvalue of the dispersion is used. -/
theorem hmsosSampledShell_physicalGrid_active
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    let G := hmsosSampledShell_physicalGrid D H Γ θ grid
    (∀ j, G.active (j + 1) ⊆ G.active j) ∧
      (∀ j i, i ∉ G.active j → G.eigenvalue j i = 0) := by
  classical
  intro G
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  have hnest (j : ℕ) := coefficientRgRetainedCutoffModes_succ_subset D j q
  refine ⟨hnest, ?_⟩
  intro j i hi
  have hcut (j : ℕ) (hi : i ∉ coefficientRgRetainedCutoffModes D j q) :
      adaptedInfraredCutoff D j (q i) = 0 := by
    by_contra hz
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hz := hcut j hi
  cases j with
  | zero =>
    have hz' := hcut 1 (fun hi' => hi (hnest 0 hi'))
    change criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0)
      false (grid i).1 (q i) = 0
    rw [criticalMatchingShell_halfCutoff]
    simp [adaptedInfraredShellCutoff, hz, hz']
  | succ j =>
    change criticalAbsorbedShell (criticalHalfCutoff D) j (R.Z j) (R.z (j + 1))
      false (grid i).1 (q i) = 0
    rw [criticalAbsorbedShell_halfCutoff, criticalAbsorbedShell]
    exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D (j + 1) _ _ _ _ _ _ hz

/-- The normalized field multiplier in the physical chart has the
square required by the sampled BBF output at the same history. -/
theorem hmsosSampledShell_physicalGrid_fieldScale_sq
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, 0 < R.Z j) →
    ∀ j, (hmsosSampledShell_physicalGrid D H Γ θ grid).fieldScale j ^ 2 =
      (1 + (R.z (j + 1) : ℂ))⁻¹ := by
  intro R hZ j
  change (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ) ^ 2 = _
  rw [lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j, inv_div, ← Complex.ofReal_pow,
    Real.sq_sqrt (div_nonneg (hZ j).le (hZ (j + 1)).le), Complex.ofReal_div]

/-- The correction chart of the zero-source normalization, in the
incoming units of each numbered shell. -/
@[expose] noncomputable def hmsosSampledShell_physicalCorrection
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ : ℝ) (hρ : 0 < ρ) : ℕ → FiniteVolumeJetChart Γ
  | 0 => 0
  | j + 1 =>
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell (j + 1)
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let z := (R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))
    witnessGridChartAlternating Γ τ (finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ)
      κ ρ s hρ (div_pos D.shell.dStar.property (by positivity))
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s z)

set_option backward.isDefEq.respectTransparency false in
/-- The balanced ordinary correction chart and the physical kinetic
matrix agree on every active grid, with the correct bare annulus. -/
theorem hmsosSampledShell_physicalCorrection_readout
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ : ℝ) (hρ : 0 < ρ) :
    let G := hmsosSampledShell_physicalGrid D H Γ θ grid
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let A := hmsosSampledShell_physicalCorrection D H Γ θ hθ κ ρ hρ
    ∀ j, WitnessGridChartBalanced (A j) ∧
      let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
      E (bilinearForm d (G.kinetic j)) = E
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (infraredScale D.shell j) (A j)) := by
  intro G τ A j
  cases j with
  | zero =>
    have hz : finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ
        (infraredScale D.shell 0) (A 0) = 0 := by
      simp [A, hmsosSampledShell_physicalCorrection, finiteVolumeBBFGridChartPolynomial,
        finiteVolumeJetRowPolynomial, finiteVolumeJetRowSymbol, finiteVolumeJetChartDecode]
    refine ⟨?_, ?_⟩
    · simp [A, hmsosSampledShell_physicalCorrection, WitnessGridChartBalanced]
    · rw [hz]
      simp [G, hmsosSampledShell_physicalGrid, bilinearForm]
  | succ j =>
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let s := infraredScale D.shell (j + 1)
    let z := (R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))
    let U := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s z
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
    obtain ⟨hU, _, hread⟩ := lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) z
    have hA : A (j + 1) = witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U := rfl
    rw [hA]
    refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ s hρ hs U hU, ?_⟩
    rw [witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ s hρ hs U
      ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU) hτ]
    exact hread.symm

end TiltedIsing.Impl.Transfer

end
