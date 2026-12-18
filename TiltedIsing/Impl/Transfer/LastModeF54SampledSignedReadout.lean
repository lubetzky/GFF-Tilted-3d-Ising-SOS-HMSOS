-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSignedTerminal
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalAssembly
import all TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalCanonicalStop
import Mathlib.Tactic

/-! # Read the bounded four-field polynomial from the physical sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

private theorem sampledTerminal_undoDual (Y : Algebra 2)
    (hshape : Y = grassmannScalarPart 2 Y • 1 + (monomialBasis 2).coord {0, 2} Y • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Y • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Y • (pair 0 0 * pair 1 1)) :
    ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2) Y = Y := by
  have h := congrArg (ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2)) hshape
  simp only [map_sub, map_add, map_mul, map_smul, map_one, physicalStop_undoPair] at h
  exact h.trans hshape.symm

set_option backward.isDefEq.respectTransparency false in
/-- A signed retained-class identity supplies the actual canonical-grid
moment at the same stop and chart used for the uniform terminal bounds.
The dual map fixes this diagonal four-field polynomial, so its scalar
and action are exactly those bounded by the terminal analysis
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledSignedReadout_of_stoppedPrefix
    (H lo hi I c K : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 0 ≤ I) (hc : 0 < c) (hK : 0 ≤ K) (C : JetFlowConstants) :
    ∃ δmax Cterm : ℝ, 0 < δmax ∧ 0 < Cterm ∧
    ∀ (D : AdaptedInfraredCutoffData) (history : SourceCriticalHistory),
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
    (∀ j, 0 < R.Z j) → (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell J
    lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff D J (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      c * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δmax → ‖U‖ ≤ K * δ →
    ∀ (X : Algebra d) (Lvac : ℂ),
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D J (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let t j := Real.sqrt (R.Z j / R.Z (j + 1))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i))
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let finite := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic (dual X) J
    let Y := IsNilpotent.exp (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ s U)
    project finite = Complex.exp Lvac • project Y →
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    ∃ Y₂ : Algebra 2,
      let z := grassmannScalarPart 2 Y₂
      z ≠ 0 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ Cterm * δ ∧
      ‖finiteVolumeConnectedInteraction (z⁻¹ • Y₂)‖ ≤ Cterm * δ ∧
      Y₂ = z • 1 + (monomialBasis 2).coord {0, 2} Y₂ • pair 0 0 +
        (monomialBasis 2).coord {1, 3} Y₂ • pair 1 1 -
        (monomialBasis 2).coord Finset.univ Y₂ • (pair 0 0 * pair 1 1) ∧
      lastModeCausalGridMoment D Γ θ grid R.Z (fun j => R.z (j + 1)) t S.J
        (Finset.univ.image e₀) select (Real.sqrt (T.scale : ℝ)) X = Complex.exp Lvac • Y₂ := by
  obtain ⟨δmax, Cterm, hδ, hCterm, hterminal⟩ :=
    lastMode_sampledTerminalReadout_of_uniformHistory H lo hi I c K hH hlo hhi hI hc hK C
  refine ⟨δmax, Cterm, hδ, hCterm, ?_⟩
  intro D history hInv R hZ hz T y S hshape J s hloStop hhiStop hq hplateau hnear hden ω d
    grid Γ θ τ U hU δ hδ₀ hδmax hUbound X Lvac q active project g cov t f kinetic dual finite
    Y hfinite e₀ select
  have hplateau' (ν : Fin 2) : adaptedInfraredCutoff D J
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1 := by
    rw [← hq ν]
    exact hplateau ν
  have hTerminal := hterminal D history hInv hZ hz S hshape hloStop hhiStop hplateau' hnear
    hden ω grid U hU δ hδ₀ hδmax hUbound
  have hRead := S.sampledCausalGridMoment_eq_terminal_of_signedRetainedFactorization
    D history ω hq hplateau grid X Y Lvac hZ hfinite
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hnil := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid
    (C.κ / 2) C.ρ s hρ hs U hU).2
  dsimp only at hRead
  conv_rhs at hRead =>
    arg -1
    arg -1
    arg -1
    dsimp only [Y]
    rw [IsNilpotent.map_exp hnil, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  obtain ⟨hexp, hlog, hne, hconn, hform⟩ := hTerminal
  refine ⟨_, hne, hexp, hlog, hconn, hform, ?_⟩
  exact hRead.trans (congrArg (Complex.exp Lvac • ·) (sampledTerminal_undoDual _ hform))

end TiltedIsing.Impl.Transfer
