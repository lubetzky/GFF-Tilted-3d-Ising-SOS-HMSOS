-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedStop
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumGuards
import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.Transfer.WitnessEndpointMovingTerminalActive
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import Mathlib.Tactic

/-! # Stopped insertion at the sampled vacuum prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The stopped marked moment uses
the kinetic counterterms and the vacuum scalar of the same sampled
unmarked prefix. Its normalized shell guards follow from the retained
prefix identity and the two summable unmarked series. The constant
precedes the member, finite grid, character, anchor and balanced input. -/
theorem witnessEndpoint_sampledMatchedStop_of_vacuumPrefix
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (bModes : ℕ) (B hi L sMin sMax : ℝ) (hB : 0 ≤ B) (hstar : 0 < cstar)
    (hhi : 0 ≤ hi) (hL : 1 ≤ L) (hsMin : 0 < sMin) (hsMax : 0 < sMax) :
    ∃ η Cterminal : ℝ, 0 < η ∧ 0 < Cterminal ∧
    ∀ {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀), O.FlowIsCausal → O.initialInteraction.PhysicalReal →
    LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H cstar C₀ →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ),
    cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := O.referenceNormalization
    let g := O.normalizedShells
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out grid p)) Y
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (Zmatched (j + 1) : ℂ) / (Zmatched j : ℂ)
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      C₀.cΓ (zero_lt_one.trans_le C₀.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    ∀ {m : ℕ}, m ≤ bModes →
    ∀ (e : Fin (m + 2) ↪ Fin d) (v : Fin d → ℂ) (gTerminal : Fin m → ℂ),
    let r : ℂ := Real.sqrt (T.scale : ℝ)
    (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
    (∀ i, i ∉ active J → v i = 0) →
    (∀ i, ‖gTerminal i‖ ≤ B) →
    (∀ i, r ^ 2 * gTerminal i = v (e (Fin.castAdd 2 i))) →
    (∀ i, e i ∈ active J) →
    (∀ l i, |jetMomentumCoordinate (momentum (e l)) i| ≤ L * s J) →
    let Yterm := readChart J (u J)
    let read := ExteriorAlgebra.map ((diracScalarGeneratorMap r id id).comp
      (lastModeGridRestriction e))
    ‖read Yterm‖ < η →
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
      (r • lastModeGridRestriction (e ∘ Fin.natAdd m))
    let U := terminal (IsNilpotent.exp Yterm)
    ∃ (aStop : ℂ) (remainder : Algebra 2),
      (∀ mark : ℂ, terminal (history (Z₀ * (1 + mark • Q₀)) J) =
        Complex.exp (vacuum J) • (U * (1 + mark • (aStop • 1 + remainder)))) ∧
      ‖aStop‖ ≤ Cterminal * q ∧
      witnessLastModeAlgebraMass remainder ≤ Cterminal * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I remainder ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨η, Cterminal, hη, hC, hstopEstimate⟩ :=
    witnessEndpoint_sampledMatchedStop_of_activePrefix H cstar C₀ bModes B hi L sMin sMax
      hB hstar hhi hL hsMin hsMax
  refine ⟨η, Cterminal, hη, hC, ?_⟩
  intro D κ₀ ρ₀ O hO hV hbudget T hT y J hlo hhi' hmin hmax Γ p Zmatched g t κ ρ s₀ Λ
    n d b grid site Z₀ cut out Y hY hd x u A vacuum a c q ha hc hq hsmall hu hA
    s θ Q₀ τ momentum active C E f R kinetic readChart history ζ hZ₀ hprefix hkinRead horder hvac
    m hm e v gTerminal r hv hvactive hg hgscale he hjet Yterm read hread terminal U
  have hρ : 0 < ρ := zero_lt_one.trans_le C₀.rho_ge_one
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  let phase := finiteVolumeBBFGridRowPhase Γ τ
  have hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
    have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    dsimp only [phase, finiteVolumeBBFGridRowPhase]
    split_ifs <;> simp [ht]
  let chart (j : ℕ) := (O.gridCorrection j).periodizedChart Γ
    (fun _ a i => phase (a i.succ).1) (fun _ a i γ => hphase (a i.succ).1 γ)
    κ ρ (s j) (half_pos C₀.κ_pos).le hρ (hs j) (O.gridCorrection_finiteAt j κ ρ)
  let correction j := readChart j (chart j)
  let sampled := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
  obtain ⟨hhist, hZeven, hcorrection, hunit, hcorrected, hlog⟩ :=
    witnessEndpoint_sampledActiveGuards_of_vacuumPrefix C₀ O hO hV T y J grid site Z₀ u A
      vacuum hu hA hZ₀ hprefix hkinRead horder hvac
  have hUnil (j : ℕ) (hj : j ≤ J) :=
    witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) (u j) (hu j hj)
  have hprefix' : E J (sampled Z₀ J) = Complex.exp (vacuum J) •
      E J (IsNilpotent.exp (readChart J (u J))) := (hhist Z₀ J le_rfl).trans (hprefix J le_rfl)
  obtain ⟨hmarked, hscalarStop, hrest, hdegree⟩ :=
    hstopEstimate O hO hbudget T hT y J hlo hhi' hmin hmax grid site Z₀ cut out Y hY hd x
      (fun j => u j + A j) a c q ha hc hq hsmall (fun j hj => (hu j hj.le).add (hA j hj))
      hunit hcorrected hlog hZeven hcorrection
      hm e v gTerminal Yterm hv hvactive hg hgscale he hjet (hUnil J le_rfl).2
      (hUnil J le_rfl).1 hread (vacuum J) hprefix'
  refine ⟨_, _, ?_, hscalarStop, hrest, hdegree⟩
  intro mark
  let ψ := r • lastModeGridRestriction (e ∘ Fin.natAdd m)
  have hψ : ψ.comp (finiteVolumeActiveModeProjection (active J)) = ψ := by
    dsimp only [ψ]
    rw [LinearMap.smul_comp]
    exact congrArg (r • ·) (gridRestriction_comp_active (e ∘ Fin.natAdd m) (active J)
      (fun i => he (Fin.natAdd m i)))
  have hproject (W : Algebra d) : terminal W = terminal (E J W) :=
    witnessEndpoint_terminalMoment_project (active J) v ψ hvactive hψ W
  let seed := Z₀ * (1 + mark • Q₀)
  calc
    terminal (history seed J) = terminal (E J (history seed J)) := hproject _
    _ = terminal (E J (sampled seed J)) := congrArg terminal (hhist seed J le_rfl).symm
    _ = terminal (sampled seed J) := (hproject _).symm
    _ = _ := hmarked mark

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The stopped marked moment uses
the kinetic counterterms and the vacuum scalar of the certified sampled
unmarked prefix. Its normalized shell guards follow from the retained
prefix identity and the two summable unmarked series. The constant
precedes the member, finite grid, character, anchor and balanced input. -/
theorem witnessEndpoint_sampledCertifiedStop_of_vacuumPrefix
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (bModes : ℕ) (B hi L sMin sMax : ℝ) (hB : 0 ≤ B) (hstar : 0 < cstar)
    (hhi : 0 ≤ hi) (hL : 1 ≤ L) (hsMin : 0 < sMin) (hsMax : 0 < sMax) :
    ∃ η Cterminal : ℝ, 0 < η ∧ 0 < Cterminal ∧
    ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory) (MP : CoefficientRgMatchedFlowParameters) (β : ℝ),
    LastModeSampledTunedHistoryAt D V Hflow MP β → V.PhysicalReal →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, 0 < R.Z j) →
    LastModeSampledF54ShellBudget D g (fun j => 1 + (R.z (j + 1) : ℂ)) H cstar C₀ →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ),
    cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let t (j : ℕ) : ℂ := Real.sqrt (R.Z j / R.Z (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out grid p)) Y
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      C₀.cΓ (zero_lt_one.trans_le C₀.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    ∀ {m : ℕ}, m ≤ bModes →
    ∀ (e : Fin (m + 2) ↪ Fin d) (v : Fin d → ℂ) (gTerminal : Fin m → ℂ),
    let r : ℂ := Real.sqrt (T.scale : ℝ)
    (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
    (∀ i, i ∉ active J → v i = 0) →
    (∀ i, ‖gTerminal i‖ ≤ B) →
    (∀ i, r ^ 2 * gTerminal i = v (e (Fin.castAdd 2 i))) →
    (∀ i, e i ∈ active J) →
    (∀ l i, |jetMomentumCoordinate (momentum (e l)) i| ≤ L * s J) →
    let Yterm := readChart J (u J)
    let read := ExteriorAlgebra.map ((diracScalarGeneratorMap r id id).comp
      (lastModeGridRestriction e))
    ‖read Yterm‖ < η →
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
      (r • lastModeGridRestriction (e ∘ Fin.natAdd m))
    let U := terminal (IsNilpotent.exp Yterm)
    ∃ (aStop : ℂ) (remainder : Algebra 2),
      (∀ mark : ℂ, terminal (history (Z₀ * (1 + mark • Q₀)) J) =
        Complex.exp (vacuum J) • (U * (1 + mark • (aStop • 1 + remainder)))) ∧
      ‖aStop‖ ≤ Cterminal * q ∧
      witnessLastModeAlgebraMass remainder ≤ Cterminal * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I remainder ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨η, Cterminal, hη, hC, hstopEstimate⟩ :=
    witnessEndpoint_sampledStop_of_supportedShells H cstar C₀ bModes B hi L sMin sMax
      hB hstar hhi hL hsMin hsMax
  refine ⟨η, Cterminal, hη, hC, ?_⟩
  intro D V Hflow MP β hHistory hV R Dh g hZ hbudget T hT y J hlo hhi' hmin hmax Γ p t κ ρ s₀ Λ
    n d b grid site Z₀ cut out Y hY hd x u A vacuum a c q ha hc hq hsmall hu hA
    s θ Q₀ τ momentum active C E f kinetic readChart history ζ hZ₀ hprefix hkinRead horder hvac
    m hm e v gTerminal r hv hvactive hg hgscale he hjet Yterm read hread terminal U
  have hρ : 0 < ρ := zero_lt_one.trans_le C₀.rho_ge_one
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  let phase := finiteVolumeBBFGridRowPhase Γ τ
  have hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
    have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    dsimp only [phase, finiteVolumeBBFGridRowPhase]
    split_ifs <;> simp [ht]
  let K := witnessSampledCertifiedGridCorrection D V Hflow
  have hfinite (j : ℕ) := witnessSampledCertifiedGridCorrection_finiteAt D V Hflow j κ ρ
  let chart (j : ℕ) := (K j).periodizedChart Γ
    (fun _ a i => phase (a i.succ).1) (fun _ a i γ => hphase (a i.succ).1 γ)
    κ ρ (s j) (half_pos C₀.κ_pos).le hρ (hs j) (hfinite j)
  let correction j := readChart j (chart j)
  let sampled := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
  obtain ⟨hzero, hsucc⟩ := witnessSampledCertifiedGridCorrection_eq_of_tunedHistory
    D V Hflow MP β hHistory hV
  obtain ⟨hhist, hZeven, hcorrection, hunit, hcorrected, hlog⟩ :=
    witnessEndpoint_sampledActiveGuards_of_localJets_and_vacuumPrefix C₀ D Hflow
      K hfinite hzero hsucc T y J hZ grid site Z₀ u A vacuum hu hA hZ₀ hprefix hkinRead horder hvac
  have hUnil (j : ℕ) (hj : j ≤ J) :=
    witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) (u j) (hu j hj)
  have hprefix' : E J (sampled Z₀ J) = Complex.exp (vacuum J) •
      E J (IsNilpotent.exp (readChart J (u J))) := (hhist Z₀ J le_rfl).trans (hprefix J le_rfl)
  obtain ⟨hmarked, hscalarStop, hrest, hdegree⟩ :=
    hstopEstimate D g R.Z hZ (witnessSampledCertifiedShells_support D Hflow)
      (by rw [witnessSampledCertifiedZ_ratio D Hflow hZ]; exact hbudget)
      T hT y J hlo hhi' hmin hmax grid site Z₀ cut out Y hY hd x
      (fun j => u j + A j) a c q ha hc hq hsmall (fun j hj => (hu j hj.le).add (hA j hj))
      correction hunit hcorrected hlog hZeven hcorrection
      hm e v gTerminal Yterm hv hvactive hg hgscale he hjet (hUnil J le_rfl).2
      (hUnil J le_rfl).1 hread (vacuum J) hprefix'
  refine ⟨_, _, ?_, hscalarStop, hrest, hdegree⟩
  intro mark
  let ψ := r • lastModeGridRestriction (e ∘ Fin.natAdd m)
  have hψ : ψ.comp (finiteVolumeActiveModeProjection (active J)) = ψ := by
    dsimp only [ψ]
    rw [LinearMap.smul_comp]
    exact congrArg (r • ·) (gridRestriction_comp_active (e ∘ Fin.natAdd m) (active J)
      (fun i => he (Fin.natAdd m i)))
  have hproject (W : Algebra d) : terminal W = terminal (E J W) :=
    witnessEndpoint_terminalMoment_project (active J) v ψ hvactive hψ W
  let seed := Z₀ * (1 + mark • Q₀)
  calc
    terminal (history seed J) = terminal (E J (history seed J)) := hproject _
    _ = terminal (E J (sampled seed J)) := congrArg terminal (hhist seed J le_rfl).symm
    _ = terminal (sampled seed J) := (hproject _).symm
    _ = _ := hmarked mark

end TiltedIsing.Impl.Transfer
