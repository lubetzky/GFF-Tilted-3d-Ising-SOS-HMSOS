-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledPhysicalForcing
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledOrdinaryChartMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumGuards
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import Mathlib.Tactic

/-! # Arbitrary-insertion forcing on the signed sampled vacuum prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical ENNReal FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The marked forcing and its exact coefficient readouts on the supplied
ordinary prefix. The degree and spatial weights are those of the vacuum
chart. The insertion can be any balanced spatial polynomial in the
anchored norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] def WitnessSampledInsertionForcingOnPrefix
    (P : JetFlowConstants) (Cmark : ℝ)
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ)
    {m d : ℕ}
    (site : Fin m ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (U : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) : Prop :=
  WitnessSampledInsertionForcingOnShellPrefix D O.normalizedShells O.referenceNormalization
    P Cmark T y J site grid U

set_option backward.isDefEq.respectTransparency false in
/-- Statement, the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`].
The two trims and signed ultraviolet seed produce one vacuum prefix and
the ordinary charts for the marked forcing on that prefix. The same
sampled member fixes the covariance, field rescaling and kinetic
correction. The shrinking ordinary mass supplies the activity bound
for every integrated shell after reducing the common activity
threshold. The threshold and forcing constant precede the member,
torus, twist, anchor, and insertion. The scalar-shell and accumulated
scalar estimates use that same vacuum prefix for every balanced endpoint. -/
theorem witnessEndpoint_sampledVacuumPrefix_with_insertionForcing_of_uvSeedAndTrims
    (MP : CoefficientRgMatchedFlowParameters) (H lo hi I cPlanar slope : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (sMin r Cmark : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingAt C sMin r Cmark)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε K Cv Cbulk : ℝ, 0 < ε ∧ 0 < K ∧ 0 < Cv ∧ 0 ≤ Cbulk ∧
    ∀ (β : ℝ) {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀), O.FlowIsCausal →
    sMin ≤ D.shell.dStar.val →
    let V := O.initialInteraction
    let Hflow := O.flow.history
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
    ∀ (y : Fin 3 → ℂ) (Jstop : ℕ),
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let J := 1 + Jstop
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
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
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
    WitnessGridChartBalanced Xuv → GrassmannEven (NormedSpace.exp initialLog) →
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
      WitnessSampledInsertionForcingOnPrefix C Cmark O T y Jstop site grid (fun j => U j + A j) ∧
      WitnessSampledInsertionScalarOnPrefix C O T y J grid (NormedSpace.exp initialLog) ∧
      (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
        Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
          hρ (hs j) (ζ j) (U j + A j) r‖) ∧
        Summable (fun r => ‖grassmannScalarPart d
          (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧ ‖vacuum J - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cv * δ ∧
      ∀ j ≤ J, project j (finite j) = Complex.exp (vacuum j) •
        project j (IsNilpotent.exp (read j (U j))) := by
  obtain ⟨ε, K, Cv, Cbulk, M, hε, hK, hCv, hCbulk, hM, vacuumPrefix⟩ :=
    witnessEndpoint_sampledVacuumPrefix_with_ordinaryMass_of_uvSeedAndTrims
      MP H lo hi I cPlanar slope hH hlo hhi hI hPlanar hSlope C Cvac
      hGram hcalc hcalcVac hκ hρVac uvRate amplitude hRate hAmp
  refine ⟨min ε (r / M), K, Cv, Cbulk, lt_min hε (div_pos hr hM), hK, hCv, hCbulk, ?_⟩
  intro β D κ₀ ρ₀ O hO hMin V Hflow δ Dh R ζ P g history t hBudget hStep hReal hHistory
    hSlopeBound hRatio hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
    T hShape hSize y Jstop θ J hloStop hhiStop Γ τ s κ cGram hρ hs hτ d m grid site
    W Xuv initialLog hp hball hrad hLocal phase hphase hVfin raw hErr q active project read
    hXuv hEven hSeed hInv hShell G Δvac cov f kinetic finite A
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  have hLo' : lo ≤ (T.scale : ℝ) * infraredScale D.shell (Jstop + 1) := by
    simpa only [J, Nat.add_comm] using hloStop
  have hHi' : (T.scale : ℝ) * infraredScale D.shell (Jstop + 1) ≤ hi := by
    simpa only [J, Nat.add_comm] using hhiStop
  obtain ⟨U, vacuum, hBal, hTerminal, hOrdinary, hOrders, hBulk, hVacuum, hPrefix⟩ :=
    vacuumPrefix β D V Hflow hBudget hStep hReal hHistory hSlopeBound hRatio hδ₁
      (hSmall.trans (min_le_left _ _)) hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
      T hShape hSize θ hθ Jstop hLo' hHi' hτ grid site W Xuv initialLog hp hball hrad hLocal
      hphase hVfin hErr hXuv hSeed hInv hShell
  have hJ : J = Jstop + 1 := Nat.add_comm 1 Jstop
  rw [← hJ] at hBal hTerminal hOrdinary hOrders hVacuum hPrefix
  have hO' := hO
  obtain ⟨_, _, _, _, _, hHistoryEq, _, hNorm, hShells, _, _⟩ := hO
  rw [← hHistoryEq] at hNorm hShells
  change O.referenceNormalization = R.Z at hNorm
  change O.normalizedShells = g at hShells
  have hζ (j : ℕ) :
      (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ) = ζ j := by
    have hZ : 0 < R.Z j := hNorm ▸ O.referenceNormalization_pos j
    rw [hNorm, (R.step j).2, Complex.ofReal_mul, mul_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hZ.ne'), Complex.ofReal_add,
      Complex.ofReal_one]
  have hSampled : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H lo C := by
    rw [hShells, funext hζ]
    exact hBudget
  refine ⟨U, vacuum, hBal, hTerminal, ?_, ?_, hOrders, hBulk, hVacuum, hPrefix⟩
  · have hMass : M * δ ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (hSmall.trans (min_le_right _ _))
    have hBounds (j : ℕ) (hj : j ≤ Jstop) :=
      hOrdinary j (by rw [hJ]; exact Nat.lt_succ_of_le hj)
    have hd : 0 < d := by
      have i : Fin d := grid.symm (0, 1)
      exact i.pos
    exact fun {n} => hForcing O H lo hSampled T hShape y Jstop hloStop
      (by simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using hMin)
      hd site grid (fun j => U j + A j)
      (fun j hj => ⟨(hBounds j hj).1, (hBounds j hj).2.trans hMass⟩) (n := n)
  · have hA := witnessEndpoint_sampledAlternatingCorrection_activeReadout C D T y grid
        (fun j => (R.z (j + 1) : ℂ) / ζ j) hτ
    have hLimit (j : ℕ) (hj : j < J) := hOrders j hj
    apply witnessEndpoint_sampledScalar_of_vacuumPrefix C H lo O hO' hReal hSampled
      T hShape y J hloStop grid site (NormedSpace.exp initialLog) U A vacuum hBal
      (fun j _ => (hA j).1) (fun j hj => (hLimit j hj).1) hEven
    · rw [hShells, hNorm]
      exact hPrefix
    · exact fun j _ => (hA j).2
    · intro j hj
      rw [hShells, funext hζ]
      exact (hLimit j hj).2.1
    · intro j hj
      rw [hShells, hNorm]
      exact (hLimit j hj).2.2

set_option backward.isDefEq.respectTransparency false in
/-- The signed finite vacuum prefix supplies the localized insertion jet
and decaying forcing on the certified corrected charts, with the same
shells, positive field normalizations and stop (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledCertifiedVacuumPrefix_with_insertionForcing_of_uvSeedAndTrims
    (MP : CoefficientRgMatchedFlowParameters) (H lo hi I cPlanar slope : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (sMin r Cmark : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt C sMin r Cmark)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε K Cv Cbulk : ℝ, 0 < ε ∧ 0 < K ∧ 0 < Cv ∧ 0 ≤ Cbulk ∧
    ∀ (β : ℝ) (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory),
    sMin ≤ D.shell.dStar.val →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    let t j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    (∀ j, 0 < R.Z j) →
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
    ∀ (y : Fin 3 → ℂ) (Jstop : ℕ),
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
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
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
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
      WitnessSampledInsertionForcingOnShellPrefix D g R.Z C Cmark T y Jstop site grid (fun j => U j + A j) ∧
      (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
        Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
          hρ (hs j) (ζ j) (U j + A j) r‖) ∧
        Summable (fun r => ‖grassmannScalarPart d
          (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧ ‖vacuum J - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cv * δ ∧
      ∀ j ≤ J, project j (finite j) = Complex.exp (vacuum j) •
        project j (IsNilpotent.exp (read j (U j))) := by
  obtain ⟨ε, K, Cv, Cbulk, M, hε, hK, hCv, hCbulk, hM, vacuumPrefix⟩ :=
    witnessEndpoint_sampledVacuumPrefix_with_ordinaryMass_of_uvSeedAndTrims
      MP H lo hi I cPlanar slope hH hlo hhi hI hPlanar hSlope C Cvac
      hGram hcalc hcalcVac hκ hρVac uvRate amplitude hRate hAmp
  refine ⟨min ε (r / M), K, Cv, Cbulk, lt_min hε (div_pos hr hM), hK, hCv, hCbulk, ?_⟩
  intro β D V Hflow hMin δ Dh R ζ P g history t hZ hBudget hStep hReal hHistory
    hSlopeBound hRatio hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
    T hShape hSize y Jstop θ J hloStop hhiStop Γ τ s κ cGram hρ hs hτ d m grid site
    W Xuv initialLog hp hball hrad hLocal phase hphase hVfin raw hErr q active project read
    hXuv hSeed hInv hShell G Δvac cov f kinetic finite A
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  obtain ⟨U, vacuum, hBal, hTerminal, hOrdinary, hOrders, hBulk, hVacuum, hPrefix⟩ :=
    vacuumPrefix β D V Hflow hBudget hStep hReal hHistory hSlopeBound hRatio hδ₁
      (hSmall.trans (min_le_left _ _)) hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
      T hShape hSize θ hθ Jstop hloStop hhiStop hτ grid site W Xuv initialLog hp hball hrad hLocal
      hphase hVfin hErr hXuv hSeed hInv hShell
  have hSampled : LastModeSampledF54ShellBudget D g
      (fun j => (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)) H lo C :=
    witnessSampledCertifiedZ_ratio D Hflow hZ ▸ hBudget
  refine ⟨U, vacuum, hBal, hTerminal, ?_, hOrders, hBulk, hVacuum, hPrefix⟩
  · have hMass : M * δ ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (hSmall.trans (min_le_right _ _))
    have hBounds (j : ℕ) (hj : j ≤ Jstop) :=
      hOrdinary j (Nat.lt_succ_of_le hj)
    have hd : 0 < d := by
      have i : Fin d := grid.symm (0, 1)
      exact i.pos
    have hLo : lo ≤ (T.scale : ℝ) * infraredScale D.shell (1 + Jstop) := by
      rwa [Nat.add_comm]
    exact fun {n} => hForcing g R.Z hZ H lo hSampled T hShape y Jstop hLo
      (by simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using hMin)
      hd site grid (fun j => U j + A j)
      (fun j hj => ⟨(hBounds j hj).1, (hBounds j hj).2.trans hMass⟩) (n := n)

end TiltedIsing.Impl.Transfer
