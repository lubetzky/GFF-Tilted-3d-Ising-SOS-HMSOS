-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCanonicalStop
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberPrefix
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedPrefixForcing
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSeedParity
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledOrdinaryChartMass
import Mathlib.Tactic

/-! # The marked coefficient with the actual signed seed and both trims -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. On the same
sampled member that supplies the ordinary forward step, the signed
ultraviolet comparison and both trims produce the vacuum prefix used
by the arbitrary balanced insertion estimate. This prefix supplies the
initial jet, decaying forcing, and scalar shells, and is used for the
terminal degree-two/four readout. The last-mode dispersion,
ultraviolet scalar and vacuum density are the ones of the canonical
normalization. The smallness threshold and the marked coefficient
constant are chosen before temperature, torus, twist and insertion. -/
theorem witnessMovingUnnormalizedInsertion_le_of_sampledSeedAndTrims
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (MP : CoefficientRgMatchedFlowParameters) (lo hi I Iterm cPlanar slope cTerm : ℝ)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope) (hIterm : 0 ≤ Iterm) (hcTerm : 0 < cTerm)
    (sMin sMax Cuv Cq Cdet B : ℝ) (hsMin : 0 < sMin) (hsMax : 0 < sMax)
    (hCuv : 0 ≤ Cuv) (hCq : 0 ≤ Cq) (hCdet : 0 < Cdet) (hB : 0 ≤ B)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost F.shapeConstant I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (r Cmark : ℝ) (hr : 0 < r) (hForcing : WitnessSampledPhysicalForcingAt C sMin r Cmark)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε Cstop : ℝ, 0 < ε ∧ 0 < Cstop ∧
    ∀ (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
      {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀) (_hO : O.FlowIsCausal),
    let V := O.initialInteraction
    let Hflow := O.flow.history
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    LastModeSampledF54ShellBudget D g ζ F.shapeConstant lo C →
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
    ∀ (T : RGTorusShape) (hT : T ∈ F.tori), F.shapeConstant ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y)
      (cut : TorusFirstStepCutoff) {d m n : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
      (site : Fin m ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
      (ω : Fin S.discarded → Fin 2),
    let J := S.J + 1
    lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    ∀ (_hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (_hCenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (_hCut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (_hSymbol : D.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (_hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (_hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (_hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (_hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν))
    (_hStop : ∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff D j (S.q ν) = 1),
    (∀ j, 0 < R.Z j) →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff D (j + 1) q ≠ 0 →
      let L := linearDispersion D.shell ν q
      let E := localDispersion D.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cTerm * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let setup := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion setup) (S.mode 0) (S.mode 1)
    let detScale := (T.scale : ℝ) ^ 2 *
      Real.exp (rgTorusVolume T * dispersionPressure (rgDressedFourierDispersion setup))
    Cdet⁻¹ * detScale ≤ ‖ΔD‖ → ‖ΔD‖ ≤ Cdet * detScale →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut MP.c.val out j)‖)) →

    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut MP.c.val out j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (MP.c.val / Real.sqrt cut.cutoff.d.1)
      (MP.c.val * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    let jet i := witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let signedLog := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet)
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (_hτ : ∀ ν x, ‖τ ν x‖ = 1)
      (RQI : RenormalizedQuasiparticleInteraction) (Xuv : FiniteVolumeJetChart Γ),
    RQI.fermiPoint = D.shell.p →
    (∀ q, momentumNorm (D.A q) ≤ 2 * s 0 → momentumNorm q ≤ RQI.radius) →
    RQI.radius ≤ jetEnlargedSamplingRadius D 0 →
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
    project 0 (NormedSpace.exp signedLog) = project 0 (IsNilpotent.exp (read 0 Xuv)) →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ Iterm →
    let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i)))
    ∀ (Δuv : ℂ),
    ‖C₀ - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D Hflow‖ ≤ Cq * δ →
    let Dk := rgDressedFourierDispersion setup
    let Δ := lastMode_sampledBulkScalar D V Hflow C.ρ C.cΓ Δuv
    let bare (ν : Fin 2) :=
      let L := linearDispersion D.shell ν (S.q ν)
      (T.scale : ℂ) * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    (∀ ν, ‖bare ν‖ ≤ B) →
    WitnessSampledInsertionScalarOnPrefix C O T y J grid (NormedSpace.exp signedLog) ∧
    ∀ {aQ cQ q₀ : ℝ},
    C.κ * Real.sqrt D.shell.dStar.val ≤ aQ → 2 * (C.ρ * Real.sqrt D.shell.dStar.val) ≤ cQ →
    ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
    HasBalancedMovingInsertionRepresentative cut y S.family S.member aQ cQ x Q q₀ →
      ‖witnessMovingUnnormalizedInsertion F β ξ T hT cut.cutoff.weights y S.family S.member Q‖ ≤
        Cstop * q₀ * rgDeletedDeterminantNormalization T Dk Δ := by
  obtain ⟨εv, K, Cv, Cbulk, hεv, hK, hCv, hCbulk, vacuumPrefix⟩ :=
    witnessEndpoint_sampledVacuumPrefix_with_insertionForcing_of_uvSeedAndTrims
      MP F.shapeConstant lo hi I cPlanar slope
      F.shapeConstant_pos hlo hhi hI hPlanar hSlope C Cvac hGram hcalc hcalcVac hκ hρVac
      sMin r Cmark hr hForcing uvRate amplitude hRate hAmp
  obtain ⟨εm, Cstop, hεm, hCstop, stopped⟩ :=
    witnessMovingUnnormalizedInsertion_le_of_sampledCanonicalStop F.shapeConstant lo hi Iterm cTerm
      sMin sMax K Cuv Cv Cq Cdet B F.shapeConstant_pos hlo hhi hIterm hcTerm hsMin hsMax
      hK.le hCuv hCv.le hCq hCdet hB C
  refine ⟨min εv εm, Cstop, lt_min hεv hεm, hCstop, ?_⟩
  intro β hβ ξ hξ D κ₀ ρ₀ O hO V Hflow hMin hMax δ Dh R ζ P g history hBudget hStep hReal hHistory
    hSlopeBound hRatio hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
    T hT hSize y hy S cut d m n out grid site ω J hloStop hhiStop hPlateau hCenter hCut hSymbol
    hActive hp hNear hq hStop hZ hScale hDen hDenTerm setup ΔD detScale hDetLo hDetHi hSum
    W C₀ φ jet signedLog Γ θ τ s κ hρ hs hτ RQI Xuv hPoint hBall hRad hLocal phase
    hPhase hVfin raw hErr q active project read hXuv hSeed hInv hShell hInvTerm Lquad Δuv hUVscalar
    hQuad Dk Δ bare hBare
  have hCausal := hO
  obtain ⟨_, _, _, _, _, hHistoryEq, _, hNormEq, hShellEq, hPrescribedEq, _⟩ := hCausal
  rw [← hHistoryEq] at hNormEq hShellEq hPrescribedEq
  change O.referenceNormalization = R.Z at hNormEq
  change O.normalizedShells = g at hShellEq
  change O.prescribedHistory = history at hPrescribedEq
  have hζ (j : ℕ) : ((O.referenceNormalization (j + 1) : ℂ) /
      (O.referenceNormalization j : ℂ)) = ζ j := by
    rw [hNormEq, (R.step j).2, Complex.ofReal_mul, mul_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hZ j).ne'), Complex.ofReal_add,
      Complex.ofReal_one]
  have hBudget' : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      F.shapeConstant lo C := by
    rw [hShellEq, funext hζ]
    exact hBudget
  have hShape := F.bounded_shape T hT
  have hDual := lastMode_sampledDualSeed_eq φ W C₀ jet
  have hEven : GrassmannEven (NormedSpace.exp signedLog) := by
    have h := S.ultravioletGridSeed_even_of_summable β ξ hT cut MP.c.val out φ jet hSum
    rw [show NormedSpace.exp signedLog = _ from hDual.symm, grassmannEven_iff_parityMap,
      parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp h]
  have hJ : 1 + S.J = J := Nat.add_comm _ _
  obtain ⟨u, vacuum, hBalanced, hMass, _, hScalarShells, hOrders, _, hVac, hPrefix⟩ :=
    vacuumPrefix β O hO hMin hBudget hStep hReal hHistory hSlopeBound hRatio hδ₁
      (hSmall.trans (min_le_left _ _)) hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
      T hShape hSize y S.J (by rw [hJ]; exact hloStop) (by rw [hJ]; exact hhiStop)
      hτ grid site RQI Xuv signedLog hPoint hBall hRad hLocal hPhase hVfin hErr
      hXuv hEven hSeed hInv hShell
  rw [hJ] at hBalanced hMass hScalarShells hOrders hVac hPrefix
  refine ⟨hScalarShells, ?_⟩
  intro aQ cQ q₀ haQ hcQ x Q hQ
  have hδ : 0 ≤ δ := (mul_pos MP.Cd_pos (Real.exp_pos _)).le
  refine stopped O hO hReal hBudget' hInvTerm hMin hMax S cut MP.c.val MP.c.property.ne'
    out grid site ω hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop hShape hloStop hhiStop
    hScale hDen hDenTerm hDetLo hDetHi hSum u vacuum hBalanced ?_ ?_ ?_ ?_ δ hδ
    (hSmall.trans (min_le_right _ _)) hMass Δuv hUVscalar ?_ hQuad hBare haQ hcQ x Q hQ
  · exact fun j hj => (hOrders j hj).1
  · intro j hj
    rw [hShellEq, hζ j]
    exact (hOrders j hj).2.1
  · intro j hj
    rw [hShellEq, hNormEq]
    exact (hOrders j hj).2.2
  · intro j hj
    rw [hShellEq, hNormEq, hDual]
    have hProjection : ExteriorAlgebra.map (finiteVolumeActiveModeProjection
        (coefficientRgRetainedCutoffModes D j q)) = project j := by
      have hModes : coefficientRgRetainedCutoffModes D j q = active j := by
        ext i
        simp [coefficientRgRetainedCutoffModes, active]
      exact congrArg (fun modes => ExteriorAlgebra.map (finiteVolumeActiveModeProjection modes)) hModes
    have hp := hPrefix j hj
    convert hp using 2
    change ExteriorAlgebra.map (finiteVolumeActiveModeProjection
      (coefficientRgRetainedCutoffModes D j q)) (IsNilpotent.exp (read j (u j))) = _
    rw [hProjection]
  · rw [hShellEq, hPrescribedEq]
    exact hVac

set_option backward.isDefEq.respectTransparency false in
/-- The unnormalized marked estimate from the certified compensated
input and signed finite prefix. The ordinary chart mass stays within
the localized contraction radius at each shell. The bound uses the
same sampled bulk scalar and stop as the unmarked normalization, with
all constants fixed before the insertion (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingUnnormalizedInsertion_le_of_certifiedSeedAndTrims
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (MP : CoefficientRgMatchedFlowParameters) (lo hi I Iterm cPlanar slope cTerm : ℝ)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope) (hIterm : 0 ≤ Iterm) (hcTerm : 0 < cTerm)
    (sMin sMax Cuv Cq Cdet B : ℝ) (hsMin : 0 < sMin) (hsMax : 0 < sMax)
    (hCuv : 0 ≤ Cuv) (hCq : 0 ≤ Cq) (hCdet : 0 < Cdet) (hB : 0 ≤ B)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost F.shapeConstant I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (r Cforce : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt C sMin r Cforce)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε Cstop : ℝ, 0 < ε ∧ 0 < Cstop ∧
    ∀ (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
      (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (Hflow : SourceCriticalHistory),
    LastModeSampledTunedHistoryAt D V Hflow MP β →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    LastModeSampledF54ShellBudget D g ζ F.shapeConstant lo C →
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
    ∀ (T : RGTorusShape) (hT : T ∈ F.tori), F.shapeConstant ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y)
      (cut : TorusFirstStepCutoff) {d m n : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
      (site : Fin m ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
      (ω : Fin S.discarded → Fin 2),
    let J := S.J + 1
    lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    ∀ (_hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (_hCenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (_hCut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (_hSymbol : D.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (_hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (_hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (_hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (_hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν))
    (_hStop : ∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff D j (S.q ν) = 1),
    (∀ j, 0 < R.Z j) →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff D (j + 1) q ≠ 0 →
      let L := linearDispersion D.shell ν q
      let E := localDispersion D.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cTerm * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let setup := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion setup) (S.mode 0) (S.mode 1)
    let detScale := (T.scale : ℝ) ^ 2 *
      Real.exp (rgTorusVolume T * dispersionPressure (rgDressedFourierDispersion setup))
    Cdet⁻¹ * detScale ≤ ‖ΔD‖ → ‖ΔD‖ ≤ Cdet * detScale →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut MP.c.val out j)‖)) →

    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut MP.c.val out j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (MP.c.val / Real.sqrt cut.cutoff.d.1)
      (MP.c.val * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    let jet i := witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let signedLog := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet)
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (_hτ : ∀ ν x, ‖τ ν x‖ = 1)
      (RQI : RenormalizedQuasiparticleInteraction) (Xuv : FiniteVolumeJetChart Γ),
    RQI.fermiPoint = D.shell.p →
    (∀ q, momentumNorm (D.A q) ≤ 2 * s 0 → momentumNorm q ≤ RQI.radius) →
    RQI.radius ≤ jetEnlargedSamplingRadius D 0 →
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
    project 0 (NormedSpace.exp signedLog) = project 0 (IsNilpotent.exp (read 0 Xuv)) →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ Iterm →
    let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i)))
    ∀ (Δuv : ℂ),
    ‖C₀ - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D Hflow‖ ≤ Cq * δ →
    let Dk := rgDressedFourierDispersion setup
    let Δ := lastMode_sampledBulkScalar D V Hflow C.ρ C.cΓ Δuv
    let bare (ν : Fin 2) :=
      let L := linearDispersion D.shell ν (S.q ν)
      (T.scale : ℂ) * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    (∀ ν, ‖bare ν‖ ≤ B) →
    ∀ {aQ cQ q₀ : ℝ},
    C.κ * Real.sqrt D.shell.dStar.val ≤ aQ → 2 * (C.ρ * Real.sqrt D.shell.dStar.val) ≤ cQ →
    ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
    HasBalancedMovingInsertionRepresentative cut y S.family S.member aQ cQ x Q q₀ →
      ‖witnessMovingUnnormalizedInsertion F β ξ T hT cut.cutoff.weights y S.family S.member Q‖ ≤
        Cstop * q₀ * rgDeletedDeterminantNormalization T Dk Δ := by
  obtain ⟨εv, K, Cv, _, hεv, hK, hCv, _, vacuumPrefix⟩ :=
    witnessEndpoint_sampledCertifiedVacuumPrefix_with_insertionForcing_of_uvSeedAndTrims
      MP F.shapeConstant lo hi I cPlanar slope
      F.shapeConstant_pos hlo hhi hI hPlanar hSlope C Cvac hGram hcalc hcalcVac hκ hρVac
      sMin r Cforce hr hForcing uvRate amplitude hRate hAmp
  obtain ⟨εm, Cstop, hεm, hCstop, stopped⟩ :=
    witnessMovingUnnormalizedInsertion_le_of_certifiedSampledStop F.shapeConstant lo hi Iterm cTerm
      sMin sMax K Cuv Cv Cq Cdet B F.shapeConstant_pos hlo hhi hIterm hcTerm hsMin hsMax
      hK.le hCuv hCv.le hCq hCdet hB C
  refine ⟨min εv εm, Cstop, lt_min hεv hεm, hCstop, ?_⟩
  intro β hβ ξ hξ D V Hflow hHistoryCert hMin hMax δ Dh R ζ P g history hBudget hStep hReal hHistory
    hSlopeBound hRatio hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
    T hT hSize y hy S cut d m n out grid site ω J hloStop hhiStop hPlateau hCenter hCut hSymbol
    hActive hp hNear hq hStop hZ hScale hDen hDenTerm setup ΔD detScale hDetLo hDetHi hSum
    W C₀ φ jet signedLog Γ θ τ s κ hρ hs hτ RQI Xuv hPoint hBall hRad hLocal phase
    hPhase hVfin raw hErr q active project read hXuv hSeed hInv hShell hInvTerm Lquad Δuv hUVscalar
    hQuad Dk Δ bare hBare
  have hShape := F.bounded_shape T hT
  have hDual := lastMode_sampledDualSeed_eq φ W C₀ jet
  obtain ⟨u, vacuum, hBalanced, hMass, _, hOrders, _, hVac, hPrefix⟩ :=
    vacuumPrefix β D V Hflow hMin hZ hBudget hStep hReal hHistory hSlopeBound hRatio hδ₁
      (hSmall.trans (min_le_left _ _)) hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
      T hShape hSize y S.J hloStop hhiStop hτ grid site RQI Xuv signedLog hPoint hBall hRad hLocal hPhase
      hVfin hErr hXuv hSeed hInv hShell
  have hζ := witnessSampledCertifiedZ_ratio D Hflow hZ
  intro aQ cQ q₀ haQ hcQ x Q hQ
  have hδ : 0 ≤ δ := (mul_pos MP.Cd_pos (Real.exp_pos _)).le
  refine stopped D V Hflow MP hHistoryCert hReal hZ hBudget hInvTerm hMin hMax S cut MP.c.val
    MP.c.property.ne' out grid site ω hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop hShape
    hloStop hhiStop hScale hDen hDenTerm hDetLo hDetHi hSum u vacuum hBalanced ?_ ?_ ?_ ?_ δ hδ
    (hSmall.trans (min_le_right _ _)) hMass Δuv hUVscalar hVac hQuad hBare haQ hcQ x Q hQ
  · exact fun j hj => (hOrders j hj).1
  · intro j hj
    rw [congrFun hζ j]
    exact (hOrders j hj).2.1
  · exact fun j hj => (hOrders j hj).2.2
  · intro j hj
    rw [hDual]
    have hProjection : ExteriorAlgebra.map (finiteVolumeActiveModeProjection
        (coefficientRgRetainedCutoffModes D j q)) = project j := by
      have hModes : coefficientRgRetainedCutoffModes D j q = active j := by
        ext i
        simp [coefficientRgRetainedCutoffModes, active]
      exact congrArg (fun modes => ExteriorAlgebra.map (finiteVolumeActiveModeProjection modes)) hModes
    have hp := hPrefix j hj
    convert hp using 2
    change ExteriorAlgebra.map (finiteVolumeActiveModeProjection
      (coefficientRgRetainedCutoffModes D j q)) (IsNilpotent.exp (read j (u j))) = _
    rw [hProjection]

end TiltedIsing.Impl.Transfer
