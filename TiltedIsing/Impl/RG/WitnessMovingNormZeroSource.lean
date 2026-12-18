-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingNormTerminal
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberReadout
import Mathlib.Tactic

/-! # Slice-uniform zero-source readout of one sampled member

`lastMode_sampledZeroSource_of_memberSeedAndQuadrature`
(`TiltedIsing/Impl/Transfer/LastModeF54SampledMemberReadout.lean`) uses its slice `F` only through
`F.shapeConstant`, its positivity, the shape bound on its tori, and as the slice of the Berezin
integral. Same statement and proof with a number `H` and the slice after the constants.
-/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Slice-uniform form of `lastMode_sampledZeroSource_of_memberSeedAndQuadrature`: the number `H`
replaces `F.shapeConstant`, and the slice `F` follows the constants. Use the compensated ultraviolet seed and both trims, then read the
signed terminal polynomial at the very same sampled stop. This bounds
the actual zero-source prefactor, action and bulk scalar
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem packet6_sampledZeroSource_of_memberSeedAndQuadrature_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (H : ℝ) (hH : 0 < H)
    (MP : CoefficientRgMatchedFlowParameters) (lo hi I Iterm cPlanar slope cTerm : ℝ)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope) (hIterm : 0 ≤ Iterm) (hcTerm : 0 < cTerm)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε Cv Cbulk Ct : ℝ, 0 < ε ∧ 0 < Cv ∧ 0 ≤ Cbulk ∧ 0 < Ct ∧
    ∀ (F : RGAdmissible Ξ), (∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H) →
    ∀ (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
      (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory),
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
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
    ∀ (T : RGTorusShape) (hT : T ∈ F.tori), H ^ 2 / 4 ≤ (T.scale : ℝ) →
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
    (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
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
    ΔD ≠ 0 →
    setup.mu = kasteleynSymbol cut.cutoff.weights →
    (∀ k, rgDressedFourierDispersion setup k = 0 ↔
      k = rgFourierProjection (D.shell.p 0) ∨ k = rgFourierProjection (D.shell.p 1)) →
    S.mode 0 ≠ S.mode 1 →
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
    (∀ x, ‖θ x‖ = 1) →
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1)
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
    ∀ (Δuv : ℂ) (Cuv Cq K₂ : ℝ),
    ‖lastMode_sampledQuadraticDensity D Hflow‖ ≤ K₂ * δ →
    ‖C₀ - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D Hflow‖ ≤ Cq * δ →
    let Dk := rgDressedFourierDispersion setup
    let Δ := lastMode_sampledBulkScalar D V Hflow C.ρ C.cΓ Δuv
    let bare (ν : Fin 2) :=
      let L := linearDispersion D.shell ν (S.q ν)
      (T.scale : ℂ) * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ‖Δ‖ ≤ ‖Δuv‖ + (Cbulk + K₂) * δ ∧
    ∃ data : WitnessLastModeZeroSource T y Dk Δ
      (rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights y hy.1 (fun _ => 0))
      ((Cuv + Cv + Cq + Ct) * δ),
      data.plusZero = rgFourierProjection (D.shell.p 0) ∧
      data.minusZero = rgFourierProjection (D.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Ct) * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data := by
  obtain ⟨εv, K, Cv, Cbulk, hεv, hK, hCv, hCbulk, hPrefix⟩ :=
    lastMode_sampledMemberPrefix_of_uvSeedAndTrims MP H lo hi I cPlanar slope
      hH hlo hhi hI hPlanar hSlope C Cvac hGram hcalc hcalcVac hκ hρVac
      uvRate amplitude hRate hAmp
  obtain ⟨εt, Ct, hεt, hCt, terminal⟩ :=
    packet6_sampledTerminalNormalization_of_retainedFactorization_uniform (Ξ := Ξ) H hH lo hi Iterm cTerm K
      hlo hhi hIterm hcTerm hK.le C
  refine ⟨min εv εt, Cv, Cbulk, Ct, lt_min hεv hεt, hCv, hCbulk, hCt, ?_⟩
  intro F hF β hβ ξ hξ D V Hflow δ Dh R ζ P g history hBudget hStep hReal hHistory hSlopeBound hRatio
    hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac T hT hSize y hy S
    cut d m n out grid site ω J hloStop hhiStop hPlateau hCenter hCut hSymbol hActive hP hNear hq hStop
    hZ hScale hQuarter hDen hDenTerm setup ΔD hΔD hMu hZeros hDistinct hSum W C₀ φ jet signedLog
    Γ θ τ hθ s κ cGram hρ hs hτ RQI Xuv hPoint hBall hRad hLocal phase hPhase hVfin raw
    hErr q active project read hXuv hSeed hInv hShell hInvTerm Lquad Δuv Cuv Cq K₂ hDensity
    hUVscalar hQuad Dk Δ bare Cpair
  letI := jetF54SamplingKernel D
  have hShape := hF T hT
  obtain ⟨U, Lvac, hU, hMass, hBulk, hVac, hFinite⟩ :=
    hPrefix β D V Hflow hBudget hStep hReal hHistory hSlopeBound hRatio hδ₁
      (hSmall.trans (min_le_left _ _)) hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac
      T hShape hSize θ hθ S.J hloStop hhiStop hτ grid site RQI Xuv signedLog hPoint hBall hRad
      hLocal hPhase hVfin hErr hXuv hSeed hInv hShell
  have hδ : 0 ≤ δ := (mul_pos MP.Cd_pos (Real.exp_pos _)).le
  have hDual := lastMode_sampledDualSeed_eq φ W C₀ jet
  let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
    bilinearForm d (Matrix.diagonal jet))
  change ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X = NormedSpace.exp signedLog at hDual
  have hOutput := terminal F hF hβ hξ hT hy D Hflow V S cut MP.c.val MP.c.property.ne' out grid ω
    hInvTerm hPlateau hCenter hCut hSymbol hActive hP hNear hq hStop hZ hScale hDen hΔD hMu hZeros
    hDistinct hSum hQuarter hloStop hhiStop hDenTerm U hU δ hδ
    (hSmall.trans (min_le_right _ _)) hMass Lvac
  refine ⟨?_, hOutput ?_ Δuv Cuv Cv Cq hUVscalar hVac hQuad⟩
  · dsimp only [Δ, lastMode_sampledBulkScalar]
    calc
      _ ≤ (‖Δuv‖ + Cbulk * δ) + K₂ * δ :=
        (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hBulk)) hDensity)
      _ = _ := by ring
  · dsimp only
    rw [show _ = _ from hDual]
    exact hFinite

end TiltedIsing.Impl.Transfer
