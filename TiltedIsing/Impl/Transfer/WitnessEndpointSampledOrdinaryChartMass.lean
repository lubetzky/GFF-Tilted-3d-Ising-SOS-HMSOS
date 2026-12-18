-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Transfer.LastModeF54SampledVacuumHistory
import TiltedIsing.Impl.Transfer.LastModeF54SampledSeedRestart
import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberBudget
import Mathlib.Tactic

/-! # The ordinary chart mass on the sampled witness prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Statement, the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`].
For the compensated sampled member and fixed chart constants, the signed
ultraviolet seed and the two trim estimates give the balanced incoming
ordinary chart at each shell before the physical stop. Its normalized
chart mass is at most `M * δ` in the same degree weight used by the marked
expansion. The vacuum prefix and its terminal chart are read from this
history. The coefficient `M` and the smallness threshold precede temperature,
torus, twist, stopping index, and insertion. -/
theorem witnessEndpoint_sampledVacuumPrefix_with_ordinaryMass_of_uvSeedAndTrims
    (MP : CoefficientRgMatchedFlowParameters) (H lo hi I cPlanar slope : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε K Cv Cbulk M : ℝ, 0 < ε ∧ 0 < K ∧ 0 < Cv ∧ 0 ≤ Cbulk ∧ 0 < M ∧
    ∀ (β : ℝ) (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory),
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    let t j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    LastModeSampledF54ShellBudget D g ζ H lo C →
    (letI := jetF54SamplingKernel D
     let output j := ((sourceRGIntegration D g).flowOutput D.shell history V j).localReadout
       (infraredScale Dh.shell (j + 1))
     SourceCriticalForwardStep (fun _ j =>
       ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
         fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
           (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
         (output j).quartic - (P.localCoefficients j).quartic⟩) Hflow) →
    V.PhysicalReal → SourceCriticalHistoryReal Hflow →
    (∀ ν, ‖D.shell.differential ν‖ ≤ slope) →
    (∀ j, |R.z (j + 1)| ≤ MP.C * δ ^ 2) →
    δ ≤ 1 → δ ≤ ε → MP.C * δ ^ 2 < 1 →
    2 * max 1 MP.C * δ ≤ min C.ε₀ Cvac.ε₀ →
    ∀ quarticLimit : ℝ,
    (∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
      |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - quarticLimit| ≤
        MP.C * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j)) →
    |quarticLimit| ≤ MP.C * δ →
    (∀ j, SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j)) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      Cvac.κ Cvac.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * Cvac.cS * δ) →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (Jstop : ℕ),
    let J := Jstop + 1
    lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (W : RenormalizedQuasiparticleInteraction) (Xuv : FiniteVolumeJetChart Γ)
      (initialLog : Algebra d),
    W.fermiPoint = D.shell.p →
    (∀ q, momentumNorm (D.A q) ≤ 2 * s 0 → momentumNorm q ≤ W.radius) →
    W.radius ≤ jetEnlargedSamplingRadius D 0 →
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 →
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1) (hVfin : V.FiniteAt κ C.ρ (s 0)),
    let raw := V.periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hVfin
    ‖Xuv - raw‖ ≤ amplitude * δ * Real.exp (-uvRate * Real.sqrt (T.scale * s 0)) →
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff D j (q i) ≠ 0)
    let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    WitnessGridChartBalanced Xuv →
    project 0 (NormedSpace.exp initialLog) = project 0 (IsNilpotent.exp (read 0 Xuv)) →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) cGram r
      (G.flowInput D.shell history V j)
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / ζ j) * linearDispersion D.shell (grid i).1 (q i))
    let finite := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic
      (NormedSpace.exp initialLog)
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
            ((R.z (j + 1) : ℂ) / ζ j))
    ∃ (U : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
      (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧ ‖U J‖ ≤ K * δ ∧
      (∀ j < J, WitnessGridChartBalanced (U j + A j) ∧
        (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ M * δ) ∧
      (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
        Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
          hρ (hs j) (ζ j) (U j + A j) r‖) ∧
        Summable (fun r => ‖grassmannScalarPart d
          (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧ ‖vacuum J - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cv * δ ∧
      ∀ j ≤ J, project j (finite j) = Complex.exp (vacuum j) •
        project j (IsNilpotent.exp (read j (U j))) := by
  let B := max 1 MP.C
  let M₀ := 3 * Cvac.cS + Cvac.C₁ * (Cvac.CLoc * (2 * B)) ^ 2 + Cvac.CLoc * (2 * B)
  let Mkin := 8 * C.ρ ^ 2 * slope * MP.C
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hM₀ : 0 ≤ M₀ := by
    dsimp only [M₀]
    have hdecay : jetFlowDecay < 1 := by
      unfold jetFlowDecay
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hden := sub_pos.mpr hdecay
    unfold JetFlowConstants.C₁ JetFlowConstants.cR JetFlowConstants.CLoc
    positivity [Cvac.cS_pos, Cvac.c₁_pos, Cvac.cΓ_pos, Cvac.mom₁_pos, Cvac.mom₂_pos]
  have hMkin : 0 ≤ Mkin := by dsimp only [Mkin]; positivity [MP.C_pos]
  obtain ⟨K, Cv, Cbulk, ε, rate, _, mass, E, hK, hCv, hCbulk, hε, hr, _, hm, hE, hVac⟩ :=
    lastMode_sampledF54Vacuum_of_compensatedHistory H lo hi I cPlanar hH hlo hhi hI hPlanar
      C hGram uvRate M₀ Mkin amplitude hRate hM₀ hMkin hAmp hcalc
  let Λ := C.c₁ / C.cΓ
  let M := 1 + Λ * (mass + E) / 2
  have hΛ : 0 < Λ := div_pos C.c₁_pos C.cΓ_pos
  refine ⟨ε, K, Cv, Cbulk, M, hε, hK, hCv, hCbulk,
    add_pos_of_pos_of_nonneg zero_lt_one (by positivity), ?_⟩
  intro β D V Hflow δ Dh R ζ P g history t hBudget hStep hReal hHistory hDifferential hRatio hδ₁ hSmall hScalar
    hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac T hShape hSize θ hθ Jstop J hloStop hhiStop
    Γ τ s κ cGram hρ hs hτ d m grid site W Xuv initialLog hp hball hrad hLocal phase hphase hVfin raw
    hErr q active project read hXuv hSeed hInv hShell G Δvac cov f kinetic finite A
  letI := jetF54SamplingKernel D
  let η := 2 * B * δ
  have hδ : 0 ≤ δ := (mul_pos MP.Cd_pos (Real.exp_pos _)).le
  obtain ⟨hZ, _, hInputFlow, hInput⟩ :=
    lastMode_sampledMemberInputBudget_of_jetBound MP C Cvac hcalc hcalcVac hκ hρVac
      β D V Hflow limit hδ₁ hSmallBoth hScalar hFlow hLimit Γ phase hphase
      hRatio hBudget.1 hShellVac hTrim hTrimVac
  have hUV := lastMode_sampledSeedRestart_of_uvReadout D V Hflow W hp hball hrad Γ θ C δ η J
    grid Xuv initialLog hτ hLocal (hInputFlow J) hVfin hXuv hSeed
  obtain ⟨hbare, hU₀, hSeed', hNorm⟩ := hUV
  have hbare' : (G.flowInput D.shell history V 0).FiniteAt κ C.ρ (s 0) := by
    set_option backward.isDefEq.respectTransparency true in
      exact hbare
  let bulk := (G.flowInput D.shell history V 0).periodizedChart Γ phase hphase κ C.ρ (s 0)
    (half_pos C.κ_pos).le hρ (hs 0) hbare'
  let U₀ := Xuv + (bulk - raw)
  have hErr' : ‖U₀ - bulk‖ ≤ amplitude * δ * Real.exp (-uvRate * Real.sqrt (T.scale * s 0)) := by
    set_option backward.isDefEq.respectTransparency true in
      exact hNorm.le.trans hErr
  have hζ (j : ℕ) : |R.z (j + 1)| ≤ 1 / 2 := by
    calc
      _ = ‖ζ j - 1‖ := by
        change |R.z (j + 1)| = ‖1 + (R.z (j + 1) : ℂ) - 1‖
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C.ε₀ := (hBudget.2.1 j).1
      _ ≤ 1 / 2 := (@JetFlowCalculusBounds.radius_le lastMode_commonF54SamplingKernel C hcalc).trans (by norm_num)
  have hkin := lastMode_sampledCorrection_norm_le_of_scalarBound C slope MP.C hSlope MP.C_pos.le
    D Hflow hDifferential δ hδ hδ₁ hζ hRatio Γ τ hτ Jstop
  obtain ⟨sampled, rawBulk, hVac⟩ :=
    hVac D V Hflow δ hZ hBudget hStep hReal hHistory T hShape hSize θ hθ Jstop hloStop hhiStop
      hτ grid site W U₀ η hphase (hInputFlow J) hδ hSmall (fun j => (hInput j).2)
      hkin hbare' hErr' hU₀ hInv hShell
  obtain ⟨_, _, hBal, hWind, _, _, _, hChart, _, _, _, hMass, hOrders, hBulk, hVacErr, hPrefix⟩ := hVac
  let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ
    A (fun j => sampled (j + 1) - rawBulk j) U₀
  let vacuum j := ∑ k ∈ Finset.range j, ∑' r, grassmannScalarPart d
    (finiteVolumeBBFGridLogCoefficient (cov k) (f k) (read k (U k + A k)) r)
  have hCorrection (j : ℕ) : WitnessGridChartBalanced (A j) := by
    cases j with
    | zero => simp [A, WitnessGridChartBalanced]
    | succ j =>
      exact witnessGridChart_alternating_balanced Γ τ hτ κ C.ρ (s (j + 1))
        hρ (hs (j + 1)) _ (lastMode_causalLinearCorrectionChart_activeReadout
          Γ D θ hθ grid κ C.ρ hρ (j + 1) ((R.z (j + 1) : ℂ) / ζ j)).1
  have hOrdinary (j : ℕ) (hj : j < J) : WitnessGridChartBalanced (U j + A j) ∧
      Λ * ‖U j + A j‖ / 2 ≤ M * δ := by
    refine ⟨(hBal j hj.le).add (hCorrection j), ?_⟩
    have hExp : Real.exp (-(rate / 2) * Real.sqrt ((T.scale : ℝ) * s j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (half_pos hr).le) (Real.sqrt_nonneg _))
    have hErr : ‖U j - sampled j‖ ≤ E * δ :=
      (hWind j hj.le).trans (mul_le_of_le_one_right (mul_nonneg hE hδ) hExp)
    have hTotal : ‖U j + A j‖ ≤ (mass + E) * δ := by
      calc
        ‖U j + A j‖ = ‖(sampled j + A j) + (U j - sampled j)‖ := by
          congr 1
          abel
        _ ≤ ‖sampled j + A j‖ + ‖U j - sampled j‖ := norm_add_le _ _
        _ ≤ mass * δ + E * δ := add_le_add (hChart j hj) hErr
        _ = (mass + E) * δ := by ring
    calc
      Λ * ‖U j + A j‖ / 2 ≤ Λ * ((mass + E) * δ) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTotal hΛ.le) (by norm_num)
      _ = (Λ * (mass + E) / 2) * δ := by ring
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hδ
  refine ⟨U, vacuum, hBal, hMass, hOrdinary, hOrders, hBulk, hVacErr, ?_⟩
  intro j hj
  have h := (hPrefix initialLog 0 hSeed' j hj).1
  change project j (witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic
      (NormedSpace.exp ((0 : ℂ) • 1 + initialLog)) j) =
    Complex.exp (0 + vacuum j) • project j (IsNilpotent.exp (read j (U j))) at h
  rw [zero_smul, zero_add, zero_add] at h
  exact h

end TiltedIsing.Impl.Transfer
