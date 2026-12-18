-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalUnits
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCausalMoment
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import all TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalCanonicalStop
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # The marked pencil at the physical sampled grid stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A marked
terminal pencil on the retained vacuum history gives the actual causal
grid moment with the same scalar and selected modes. The only covariance
rescaling uses the sampled member's last field change. Its inverse is
bounded by the shell budget. The remainder loses a fixed factor chosen
before the sampled member, grid, twist, stop and insertion. -/
theorem witnessEndpoint_sampledGridMoment_of_certifiedVacuumPencil :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory),
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh
        (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
      (∀ j, 0 < R.Z j) →
      ∀ (H lo : ℝ) (P : JetFlowConstants),
      LastModeSampledF54ShellBudget D g
        (fun j => (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)) H lo P →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (J : ℕ) (discarded : Finset (Fin d)) (selected : Fin 2 → Fin d)
        (scale : ℝ) (X : ℂ → Algebra d) (vacuum z : ℂ) (U remainder : Algebra 2),
      let Z := R.Z
      let t j := Real.sqrt (Z j / Z (j + 1))
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
      let L i := linearDispersion D.shell (grid i).1 (q i)
      let kinetic : ℕ → Algebra d
        | 0 => 0
        | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
            if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
            else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
      let v i := if i ∈ discarded then
          (Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q i) : ℂ) /
            ((Z J : ℂ) * L i + (localDispersion D.shell (grid i).1 (q i) - L i)))
        else 0
      let a := (t J : ℂ)⁻¹
      let ψ := (scale : ℂ) • lastModeGridRestriction selected
      let finite mark := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id)
        f kinetic (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) (X mark)) (J + 1)
      (∀ mark, finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i))
        LinearMap.id ψ (finite mark) = vacuum • (U * (1 + mark • (z • 1 + remainder)))) →
      let read := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2))
      (∀ mark, lastModeCausalGridMoment D Γ θ grid Z (fun j => R.z (j + 1)) t J
        discarded selected scale (X mark) =
          vacuum • (read U * (1 + mark • (z • 1 + read remainder)))) ∧
      witnessLastModeAlgebraMass (read remainder) ≤ B * witnessLastModeAlgebraMass remainder := by
  obtain ⟨B, hB, hterminal⟩ := witnessEndpoint_signedTerminalPencil_of_rescaled
  refine ⟨B, hB, ?_⟩
  intro D Hflow R Dh g hR H lo P hbudget Γ _ θ d grid J discarded selected scale X vacuum z U remainder
    Z t τ q cov f L kinetic v a ψ finite hP read
  have hRatio : ‖(Z (J + 1) : ℂ) / (Z J : ℂ) - 1‖ ≤ P.ε₀ := (hbudget.2.1 J).1
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hRatio
  have ha : ‖a‖ ≤ 2 := by
    change ‖(↑√(Z J / Z (J + 1)) : ℂ)⁻¹‖ ≤ 2
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv, inv_div]
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2
    have hε : P.ε₀ ≤ 1 / 96 := P.epsilon_le.trans (min_le_left _ _)
    linarith [(abs_le.mp hRatio).2]
  obtain ⟨hPencil, hMass⟩ := hterminal (Matrix.diagonal fun i => a ^ 2 * v i) ψ
    a vacuum z ha finite U remainder hP
  refine ⟨fun mark => ?_, hMass⟩
  let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
  let undo := ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2)
  let F := a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  have hv : Matrix.diagonal (fun i => a ^ 2 * v i) = a ^ 2 • Matrix.diagonal v := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hf : (a • (-firstBulkDualGeneratorMap 2)).comp ψ = (-firstBulkDualGeneratorMap 2).comp (ψ.comp F) := by
    simp [F, LinearMap.comp_smul, LinearMap.smul_comp]
  have hMoment := lastMode_sampledCausalGridMoment_eq_outputRescaled D Hflow Γ θ grid J
    discarded selected scale (dual (X mark)) hR
  have hMember :
      lastModeCausalGridMoment D Γ θ grid Z (fun j => R.z (j + 1)) t J
        discarded selected scale (dual (X mark)) =
          finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id (ψ.comp F) (finite mark) := by
    dsimp only [v, a, finite, f, cov, t, ψ, F, dual]
    exact hMoment
  rw [show dual = ExteriorAlgebra.map (firstBulkDualGeneratorMap d) from rfl,
    lastModeCausalGridMoment_map_dual] at hMember
  have hUndo := congrArg undo hMember
  rw [show undo = ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2) from rfl,
    physicalStop_undoDual] at hUndo
  rw [hUndo]
  have htransport := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external
    (a ^ 2 • Matrix.diagonal v) (-firstBulkDualGeneratorMap 2))
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod
      (ψ.comp F)) (finite mark))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at htransport
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at htransport
  change finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id
      ((-firstBulkDualGeneratorMap 2).comp (ψ.comp F)) (finite mark) =
      undo (finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id (ψ.comp F) (finite mark))
    at htransport
  rw [← htransport, ← hf, ← hv]
  exact hPencil mark

set_option backward.isDefEq.respectTransparency false in
/-- Use the terminal pencil on the canonical shells of a matched sampled output. -/
theorem witnessEndpoint_sampledGridMoment_of_vacuumPencil :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ), O.FlowIsCausal →
      ∀ (H lo : ℝ) (P : JetFlowConstants),
      LastModeSampledF54ShellBudget D O.normalizedShells
        (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
        H lo P →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (J : ℕ) (discarded : Finset (Fin d)) (selected : Fin 2 → Fin d)
        (scale : ℝ) (X : ℂ → Algebra d) (vacuum z : ℂ) (U remainder : Algebra 2),
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
      let Z := O.referenceNormalization
      let t j := Real.sqrt (Z j / Z (j + 1))
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let cov j := finiteVolumeBBFGridCovariance Γ τ grid (O.normalizedShells j)
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
      let L i := linearDispersion D.shell (grid i).1 (q i)
      let kinetic : ℕ → Algebra d
        | 0 => 0
        | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
            if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
            else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
      let v i := if i ∈ discarded then
          (Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q i) : ℂ) /
            ((Z J : ℂ) * L i + (localDispersion D.shell (grid i).1 (q i) - L i)))
        else 0
      let a := (t J : ℂ)⁻¹
      let ψ := (scale : ℂ) • lastModeGridRestriction selected
      let finite mark := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id)
        f kinetic (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) (X mark)) (J + 1)
      (∀ mark, finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i))
        LinearMap.id ψ (finite mark) = vacuum • (U * (1 + mark • (z • 1 + remainder)))) →
      let read := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2))
      (∀ mark, lastModeCausalGridMoment D Γ θ grid Z (fun j => R.z (j + 1)) t J
        discarded selected scale (X mark) =
          vacuum • (read U * (1 + mark • (z • 1 + read remainder)))) ∧
      witnessLastModeAlgebraMass (read remainder) ≤ B * witnessLastModeAlgebraMass remainder := by
  obtain ⟨B, hB, readout⟩ := witnessEndpoint_sampledGridMoment_of_certifiedVacuumPencil
  refine ⟨B, hB, ?_⟩
  intro D κ ρ O hO H lo P hbudget
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  obtain ⟨_, _, _, _, _, hH, _, hZ, hg, _, _⟩ := hO
  rw [← hH] at hZ hg
  change O.referenceNormalization = R.Z at hZ
  have hR (j : ℕ) : 0 < R.Z j := hZ ▸ O.referenceNormalization_pos j
  have h := readout D O.flow.history hR H lo P
  rw [← hg, ← hZ] at h
  exact h hbudget

end TiltedIsing.Impl.Transfer
