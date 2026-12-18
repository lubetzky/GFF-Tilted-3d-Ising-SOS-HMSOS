-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalFrame
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberPrefix
import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalPolynomial
import TiltedIsing.Impl.Transfer.LastModeFourierPhase
import Mathlib.Tactic

/-! # Retain the full zero-source polynomial on the sampled normalization frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The finite readout of one sampled member, with the scalar and chart
fixed before the torus and twist. The frame certificates are retained for
the same stopped coordinates as the partition identity (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def LastModeSampledStoppedReadoutWithPolynomialAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (N₀ : ℕ) (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ) : Prop :=
  let P := F.physicalSetup M.param
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
  (∀ j, 0 < R.Z j) ∧ (∀ j, |R.z (j + 1)| ≤ 1 / 4) ∧
  ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
  ∃ S : LastModeMovingCoordinates T y,
    (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar) = ⟨F.toFast, M.param⟩ ∧
    lo ≤ (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ∧
    (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ≤ 2 * lo ∧
    (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.chart j (S.q ν) = 1) ∧
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) ∧
    (∀ ν, rgFourierProjection (M.chart.shell.p ν + S.q ν) = S.mode ν ∧
      ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.chart.shell.p ν))) ∧
    ∃ data : WitnessLastModeZeroSource T y (rgDressedFourierDispersion P) Δ
      (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) (Cr * δ),
      data.plusZero = rgFourierProjection (M.chart.shell.p 0) ∧
      data.minusZero = rgFourierProjection (M.chart.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      let bare (ν : Fin 2) :=
        let L := linearDispersion M.chart.shell ν (S.q ν)
        (T.scale : ℂ) * (L + (localDispersion M.chart.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
      S.polynomial D β ξ hT w.toLiquidHoneycombWeights ∅ 0 =
        data.prefactor • NormedSpace.exp data.action ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data

/-- Finite readouts with a common cutoff for every admissible sampled
member. The admissibility predicate can pin the compensated first step
and history independently at each temperature and weight. -/
@[expose] def LastModeSampledStoppedReadoutsWithPolynomialFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M → LastModeSampledStoppedReadoutWithPolynomialAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

set_option backward.isDefEq.respectTransparency false in
/-- The normalized sampled action supplies the zero-source datum consumed
by the canonical normalization inequality. Both centers, the deleted pair,
and the bare coefficients are read from the same stopped sampled chart
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
private theorem sampledCanonicalReadout_withPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
    (w : LiquidHoneycombWeights) (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (Dk : FourierTorus → ℂ)
    (hzeros : ∀ k, Dk k = 0 ↔
      k = rgFourierProjection (D.shell.p 0) ∨ k = rgFourierProjection (D.shell.p 1))
    (hnear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (hne : S.mode 0 ≠ S.mode 1)
    (ρ cGram : ℝ) (Δuv Luv Lvac Lquad : ℂ)
    (Cuv Cv Cq Ct Cact δ : ℝ) (Y : Algebra 2)
    (hshape : Y = grassmannScalarPart 2 Y • 1 + (monomialBasis 2).coord {0, 2} Y • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Y • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Y • (pair 0 0 * pair 1 1))
    (hC : grassmannScalarPart 2 Y ≠ 0)
    (hact : ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Y)⁻¹ • Y)‖ ≤ Cact * δ)
    (hterm : Complex.exp (Complex.log (grassmannScalarPart 2 Y)) = grassmannScalarPart 2 Y)
    (htermBound : ‖Complex.log (grassmannScalarPart 2 Y)‖ ≤ Ct * δ) :
    letI := jetF54SamplingKernel D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let G := sourceRGIntegration D g
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ
      (infraredScale D.shell j) cGram r (G.flowInput D.shell A V j)
    let J := S.J
    let N : ℂ := T.scale
    let volume : ℂ := rgTorusVolume T
    let deleted := 2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ))
    let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    let bare (ν : Fin 2) :=
      let L := linearDispersion D.shell ν (S.q ν)
      N * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z J : ℂ))
    ∀ X : Algebra 2,
    let Z₀ := rgBerezin F β hβ ξ hξ T hT w y hy.1 (fun _ => 0)
    (∀ j ≤ J, 0 < R.Z j) →
    ‖Luv - volume * Δuv‖ ≤ Cuv * δ →
    ‖Lvac - volume * Δvac‖ ≤ Cv * δ →
    ‖Lquad + deleted - volume * lastMode_sampledQuadraticDensity D H‖ ≤ Cq * δ →
    Z₀ = berezin 2 X →
    X = (((phase * ((R.Z J : ℂ) / N)^2 * det) *
      Complex.exp (Luv + Lvac + Lquad)) •
        (Y * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) →
    let Δ := lastMode_sampledBulkScalar D V H ρ cGram Δuv
    let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ data : WitnessLastModeZeroSource T y Dk Δ Z₀ ((Cuv + Cv + Cq + Ct) * δ),
      data.plusZero = rgFourierProjection (D.shell.p 0) ∧
      data.minusZero = rgFourierProjection (D.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      X = data.prefactor • NormedSpace.exp data.action ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Cact) * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data := by
  intro R Dh g A G Δvac J N volume deleted phase det bare X Z₀ hZ hu hv hq hBerezin hpart Δ Cpair
  obtain ⟨r, up, um, v, hr, herror, heq⟩ :=
    lastMode_sampledNormalizedAction_of_terminalBounds D V H ρ cGram Δuv J volume N phase det
      Luv Lvac Lquad Cuv Cv Cq Ct Cact δ bare Y hshape hC hact hZ hu hv hq hterm htermBound
  let U : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  let prefactor := phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r
  refine ⟨⟨rgFourierProjection (D.shell.p 0), rgFourierProjection (D.shell.p 1), hzeros,
      S.mode 0, S.mode 1, hnear 0, hnear 1, hne, prefactor, U, ⟨_, _, _, rfl⟩,
      ?_, ?_⟩, rfl, rfl, rfl, rfl, hpart.trans heq, up, um, v, herror, rfl, ⟨r, hr, rfl⟩⟩
  · refine ⟨phase, r, ?_, hr, rfl⟩
    simp only [phase, norm_inv, lastMode_fourierJacobian_norm, inv_one]
  · rw [hBerezin, hpart, heq, map_smul, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The signed finite prefix and literal stopped polynomial give the empty-source
readout, with one terminal activity threshold and one terminal bound. The same
deleted pair, kinetic coefficients and vacuum history appear in the prefactor
and the polynomial (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem sampledTerminalNormalization_withPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (lo hi I cTerm K : ℝ) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 0 ≤ I) (hcTerm : 0 < cTerm) (hK : 0 ≤ K) (C : JetFlowConstants) :
    ∃ δmax Cterm : ℝ, 0 < δmax ∧ 0 < Cterm ∧
    ∀ {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
      {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
      (P₀ : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory)
      (V₀ : JetKernel P₀.shell.p) (S : LastModeMovingCoordinates T y)
      (cut : TorusFirstStepCutoff) (c : ℝ) (_hc : c ≠ 0) {n d : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
      (ω : Fin S.discarded → Fin 2)
      (_hInv : ‖P₀.A.symm.toContinuousLinearMap‖ ≤ I),
    ∀ (_hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (_hCenter : ∀ ν, P₀.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (_hCut : adaptedInfraredCutoff P₀ 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (_hSymbol : P₀.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (_hActive : ∀ i, 0 < adaptedInfraredCutoff P₀ 0
      (physicalTorusChartDifference (S.discardedMomentum i) (P₀.shell.p (ω i))))
    (_hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (_hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (P₀.shell.p ν)) (S.mode ν))
    (_hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (P₀.shell.p ν))
    (_hStop : ∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff P₀ j (S.q ν) = 1),
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet P₀ Hflow.lambda)
    (∀ j, 0 < R.Z j) →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff P₀ (j + 1) q ≠ 0 →
      let L := linearDispersion P₀.shell ν q
      let E := localDispersion P₀.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff P₀ (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    let P := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (S.mode 0) (S.mode 1)
    ΔD ≠ 0 →
    P.mu = kasteleynSymbol cut.cutoff.weights →
    (∀ k, rgDressedFourierDispersion P k = 0 ↔
      k = rgFourierProjection (P₀.shell.p 0) ∨ k = rgFourierProjection (P₀.shell.p 1)) →
    S.mode 0 ≠ S.mode 1 →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut c out j)‖)) →

    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P₀.shell.p
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal fun i =>
        witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)))
    (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
    let J := S.J + 1
    let s := infraredScale P₀.shell J
    lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff P₀ J q ≠ 0 →
      cTerm * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion P₀.shell ν q +
        (localDispersion P₀.shell ν q - linearDispersion P₀.shell ν q)‖) →
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist P₀.shell.p θ
    ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δmax → ‖U‖ ≤ K * δ →
    ∀ (Lvac : ℂ),
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff P₀ J (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let g := criticalCausalShells (criticalHalfCutoff P₀)
      (criticalMatchingShell (criticalHalfCutoff P₀) (adaptedInfraredCutoff P₀ 0) false) R.z R.Z false
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let t j := Real.sqrt (R.Z j / R.Z (j + 1))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff P₀ (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion P₀.shell (grid i).1 (q i))
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let finite := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic (dual X) J
    let Y := IsNilpotent.exp (finiteVolumeBBFGridChartPolynomial Γ P₀.shell.p τ grid (C.κ / 2) C.ρ s U)
    project finite = Complex.exp Lvac • project Y →
    let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog P₀ (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (P₀.shell.p (ω i)))
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder P₀ (g j) C.ρ
      (infraredScale P₀.shell j) C.cΓ r
        (letI := jetF54SamplingKernel P₀
       (sourceRGIntegration P₀ g).flowInput P₀.shell
         (criticalOuterHistory (sourceCriticalPrescribedHistory Hflow
           (fun j => 1 + (R.z (j + 1) : ℂ)))) V₀ j)
    ∀ (Δuv : ℂ) (Cuv Cv Cq : ℝ),
    ‖C₀ - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
    ‖Lvac - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity P₀ Hflow‖ ≤ Cq * δ →
    let Dk := rgDressedFourierDispersion P
    let Δ := lastMode_sampledBulkScalar P₀ V₀ Hflow C.ρ C.cΓ Δuv
    let bare (ν : Fin 2) :=
      let L := linearDispersion P₀.shell ν (S.q ν)
      (T.scale : ℂ) * (L + (localDispersion P₀.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ data : WitnessLastModeZeroSource T y Dk Δ
      (rgBerezin D β hβ ξ hξ T hT cut.cutoff.weights y hy.1 (fun _ => 0))
      ((Cuv + Cv + Cq + Cterm) * δ),
      data.plusZero = rgFourierProjection (P₀.shell.p 0) ∧
      data.minusZero = rgFourierProjection (P₀.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      S.polynomial D β ξ hT cut.cutoff.weights ∅ 0 = data.prefactor • NormedSpace.exp data.action ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Cterm) * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data := by
  obtain ⟨δmax, Ct, hδmax, hCt, hterminal⟩ := lastMode_sampledSignedReadout_of_stoppedPrefix
    D.shapeConstant lo hi I cTerm K D.shapeConstant_pos hlo hhi hI hcTerm hK C
  refine ⟨δmax, Ct, hδmax, hCt, ?_⟩
  intro β hβ ξ hξ T hT y hy P₀ Hflow V₀ S cut c hc n d out grid ω hInv hplateau hCenter hCut
    hSymbol hActive hp hNear hq hStop R hZ hscale hden P ΔD hΔ hmu hzeros hne hsum W C₀ φ X
    hz J s hloStop hhiStop hdenTerm Γ θ τ U hU δ hδ hδle hUbound Lvac q active project g cov t f
    kinetic dual finite Y hfinite Lquad Δvac Δuv Cuv Cv Cq hu hv hquad Dk Δ bare Cpair
  obtain ⟨Y₂, hY₀, hYexp, hYlog, hYact, hYshape, hY⟩ :=
    hterminal P₀ Hflow hInv hZ hz S (D.bounded_shape T hT) hloStop hhiStop hq
      (hStop _ le_rfl) hNear hdenTerm ω grid U hU δ hδ hδle hUbound X Lvac hfinite
  have hpoly := (S.sampledPolynomial_atZero_eq_causalGridMoment_of_summable P₀ Hflow ∅ cut c hc
    out grid ω hplateau hCenter hCut hSymbol hActive hp hNear hq hStop hZ hscale hden hΔ
    hsum)
  let e := grid.symm ∘ S.discardedGridEmbedding ω
  let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
    Fin.natAdd S.discarded
  let M := lastModeCausalGridMoment P₀ Γ θ grid R.Z (fun j => R.z (j + 1))
    t S.J (Finset.univ.image e) sel (Real.sqrt (T.scale : ℝ)) X
  let pref := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    ((R.Z S.J : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD
  let Q := IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))
  change M = Complex.exp Lvac • Y₂ at hY
  have hYpoly := hpoly.1
  change _ = pref • (Complex.exp (C₀ + Lquad) • (M * Q)) at hYpoly
  have hexp : Complex.exp (C₀ + Lquad) * Complex.exp Lvac =
      Complex.exp (C₀ + Lvac + Lquad) := by
    rw [← Complex.exp_add, add_right_comm C₀ Lquad Lvac]
  have hpart :
      S.polynomial D β ξ hT cut.cutoff.weights ∅ 0 =
        (pref * Complex.exp (C₀ + Lvac + Lquad)) • (Y₂ * Q) := by
    simpa only [hY, smul_mul_assoc, smul_smul, mul_assoc, hexp] using hYpoly
  have hBerezin :
      rgBerezin D β hβ ξ hξ T hT cut.cutoff.weights y hy.1 (fun _ => 0) =
        berezin 2 (S.polynomial D β ξ hT cut.cutoff.weights ∅ 0) :=
    (hpoly.2 hβ hξ hy hmu).trans (congrArg (berezin 2) hpoly.1.symm)
  exact sampledCanonicalReadout_withPolynomial hβ hξ hT hy cut.cutoff.weights
    S P₀ V₀ Hflow Dk hzeros hNear hne C.ρ C.cΓ Δuv C₀ Lvac Lquad Cuv Cv Cq Ct Ct δ Y₂
    hYshape hY₀ hYact hYexp hYlog _ (fun j _ => hZ j) hu hv hquad hBerezin hpart

set_option backward.isDefEq.respectTransparency false in
/-- Use the compensated ultraviolet seed and both trims, then read the
signed terminal polynomial at the very same sampled stop. This bounds
the actual zero-source prefactor, action and bulk scalar
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem sampledZeroSource_withPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (MP : CoefficientRgMatchedFlowParameters) (lo hi I Iterm cPlanar slope cTerm : ℝ)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hPlanar : 0 < cPlanar) (hSlope : 0 ≤ slope) (hIterm : 0 ≤ Iterm) (hcTerm : 0 < cTerm)
    (C Cvac : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost F.shapeConstant I lo C.c₁ cPlanar)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (uvRate amplitude : ℝ) (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) :
    ∃ ε Cv Cbulk Ct : ℝ, 0 < ε ∧ 0 < Cv ∧ 0 ≤ Cbulk ∧ 0 < Ct ∧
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
      S.polynomial F β ξ hT cut.cutoff.weights ∅ 0 = data.prefactor • NormedSpace.exp data.action ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Ct) * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data := by
  obtain ⟨εv, K, Cv, Cbulk, hεv, hK, hCv, hCbulk, hPrefix⟩ :=
    lastMode_sampledMemberPrefix_of_uvSeedAndTrims MP F.shapeConstant lo hi I cPlanar slope
      F.shapeConstant_pos hlo hhi hI hPlanar hSlope C Cvac hGram hcalc hcalcVac hκ hρVac
      uvRate amplitude hRate hAmp
  obtain ⟨εt, Ct, hεt, hCt, terminal⟩ :=
    sampledTerminalNormalization_withPolynomial F lo hi Iterm cTerm K
      hlo hhi hIterm hcTerm hK.le C
  refine ⟨min εv εt, Cv, Cbulk, Ct, lt_min hεv hεt, hCv, hCbulk, hCt, ?_⟩
  intro β hβ ξ hξ D V Hflow δ Dh R ζ P g history hBudget hStep hReal hHistory hSlopeBound hRatio
    hδ₁ hSmall hScalar hSmallBoth limit hFlow hLimit hShellVac hTrim hTrimVac T hT hSize y hy S
    cut d m n out grid site ω J hloStop hhiStop hPlateau hCenter hCut hSymbol hActive hP hNear hq hStop
    hZ hScale hQuarter hDen hDenTerm setup ΔD hΔD hMu hZeros hDistinct hSum W C₀ φ jet signedLog
    Γ θ τ hθ s κ hρ hs hτ RQI Xuv hPoint hBall hRad hLocal phase hPhase hVfin raw
    hErr q active project read hXuv hSeed hInv hShell hInvTerm Lquad Δuv Cuv Cq K₂ hDensity
    hUVscalar hQuad Dk Δ bare Cpair
  letI := jetF54SamplingKernel D
  have hShape := F.bounded_shape T hT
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
  have hOutput := terminal hβ hξ hT hy D Hflow V S cut MP.c.val MP.c.property.ne' out grid ω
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

set_option backward.isDefEq.respectTransparency false in
/-- Use one stopping interval and the same flow and vacuum calculi in
the ultraviolet input and the framed readout (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_sampledStoppedReadoutsWithPolynomialFor_of_shells_and_memberCutoffAndUltraviolet
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (lo I cPlanar εs : ℝ) (C Cvac : JetFlowConstants)
    (hlo : 0 < lo) (hI : 1 ≤ I) (hcPlanar : 0 < cPlanar) (hεs : 0 < εs)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (hGram : C.cΓ = lastMode_physicalShellGramCost A.shapeConstant I lo C.c₁ cPlanar)
    (hStop : LastModeSampledCompactStopAt F s A.shapeConstant lo)
    (shells : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = honeycombShellCutoff →
      LastModeSampledFrameShellsAt M A.shapeConstant lo I cPlanar εs C Cvac) :
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M →
      let D := M.chart
      let P := (F w).physicalSetup M.param
      ∃ cut : TorusFirstStepCutoff, D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      cut.cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol cut.cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
          (2 * cut.cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S cut M MP C Cvac uvRate amplitude Cuv) →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsWithPolynomialFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  let H := A.shapeConstant
  obtain ⟨Iterm, slope, cTerm, εq, K₂, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := hStop
  intro MP uvRate amplitude Cuv hRate hAmp hCuv Ready hmember
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨ε, Cv, Cbulk, Ct, hε, hCv, _, hCt, readout⟩ :=
    sampledZeroSource_withPolynomial A MP lo (2 * lo) I Iterm cPlanar slope cTerm
      hlo hhi hI hcPlanar hslope.le hIterm.le hcTerm C Cvac hGram hcalc hcalcVac hκ hρ
      uvRate amplitude hRate hAmp
  let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  let Cr := Cuv + Cv + K * MP.C + Ct
  let Cu := Cpair * Ct
  have hCr : 0 ≤ Cr :=
    add_nonneg (add_nonneg (add_nonneg hCuv hCv.le) (mul_nonneg hK MP.C_pos.le)) hCt.le
  have hCu : 0 ≤ Cu := by dsimp [Cu, Cpair]; positivity
  refine ⟨Cr, Cu, hCr, hCu, ?_⟩
  let δ := coefficientRgMovingScale MP.Cd MP.cd
  let e := min (min 1 ε) (min ((min C.ε₀ Cvac.ε₀) / (2 * max 1 MP.C))
    (min (min εs εq / MP.C) ((MP.C + 1)⁻¹)))
  have hB : 0 < 2 * max 1 MP.C :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have he : 0 < e := lt_min (lt_min one_pos hε)
    (lt_min (div_pos (lt_min C.epsilon_pos Cvac.epsilon_pos) hB)
      (lt_min (div_pos (lt_min hεs hεq) MP.C_pos)
        (inv_pos.mpr (add_pos MP.C_pos one_pos))))
  have hδ := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hsmall := hδ.eventually_le_const he
  obtain ⟨Nlarge, hNlarge⟩ := exists_nat_gt (H ^ 2 / 4)
  filter_upwards [hmember, hsmall] with β hmem hsmall
  change δ β ≤ e at hsmall
  have hδpos : 0 < δ β := mul_pos MP.Cd_pos (Real.exp_pos _)
  have hδ₁ : δ β ≤ 1 := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ β ≤ ε := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsmallBoth : 2 * max 1 MP.C * δ β ≤ min C.ε₀ Cvac.ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp
      (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδsq : (δ β) ^ 2 ≤ δ β := by nlinarith only [hδ₁, hδpos.le, mul_nonneg hδpos.le (sub_nonneg.mpr hδ₁)]
  have hη : 0 ≤ MP.C * (δ β) ^ 2 := mul_nonneg MP.C_pos.le (sq_nonneg _)
  have hηsmall : MP.C * (δ β) ^ 2 ≤ min εs εq := by
    have h := (le_div_iff₀ MP.C_pos).mp
      (hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    exact (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le).trans (by simpa only [mul_comm] using h)
  have hηlt : MP.C * (δ β) ^ 2 < 1 := by
    linarith only [hηsmall.trans ((min_le_right _ _).trans hquarter)]
  intro hβ
  obtain ⟨Nu, hNu⟩ := hmem hβ
  refine ⟨max Nu (max Ns Nlarge), ?_⟩
  intro ξ hξ w M hReady
  let D := M.chart
  let P := (F w).physicalSetup M.param
  obtain ⟨cut, hscaleD, hchi, hcut, hw, hmu, hplateau, hReal, ⟨RQI, hPoint, hBall, hRad⟩,
    hh, huv⟩ := hNu ξ hξ w M hReady
  obtain ⟨hStep, hLocal, hHistory, hRatio, limit, hFlow, hLimit⟩ := hh
  obtain ⟨hZ, hInvTerm, hSlope, hDensity, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    shells w M hscaleD hchi (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  refine ⟨hZ, hz, ?_⟩
  intro T hT hN y hy
  have hShape := A.bounded_shape T hT
  have hSize : H ^ 2 / 4 ≤ (T.scale : ℝ) :=
    hNlarge.le.trans (Nat.cast_le.mpr ((le_max_right Ns Nlarge).trans ((le_max_right _ _).trans hN)))
  obtain ⟨S, hSame, hloS, hhiS, hNorm, hq, hp, hNear, hStop, hDistinct, hScale, hDet,
    hDen, hDenTerm, ω, hActive, hQuad⟩ :=
    stopAt T hShape ((le_max_left Ns Nlarge).trans ((le_max_right _ _).trans hN)) y
  have hFast : sourceFastSetup S.family S.member = P :=
    congrArg (fun x : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup x.1 x.2) hSame
  have hCenter (ν : Fin 2) : D.shell.p ν = physicalDispersionPointCoordinates P ν := by
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hZeros (k : FourierTorus) : rgDressedFourierDispersion P k = 0 ↔
      k = rgFourierProjection (D.shell.p 0) ∨ k = rgFourierProjection (D.shell.p 1) := by
    rw [hCenter 0, hCenter 1]
    exact rgDressedFourierDispersion_zero_iff (F w) M.param k
  obtain ⟨hTrim, hTrimVac, hSeedData⟩ := huv T hT ((le_max_left _ _).trans hN) y hy S hSame
  obtain ⟨hPhase, hVfin, Xuv, hSum, hUVscalar, hErr, hBalanced, hSeed⟩ := hSeedData
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hFactor (b : ℝ) (hb : 0 ≤ b) : b * (MP.C * (δ β) ^ 2) ≤ (b * MP.C) * δ β := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le) hb
  let out := torusFirstStepImageSiteEquiv T
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  let readTail := readout β hβ ξ hξ D M.interaction M.history
    hBudget hStep hReal hHistory hSlope hRatio hδ₁ hδε hηlt hsmallBoth limit hFlow hLimit
    (fun j => (hShellVac j).2) hTrim hTrimVac T hT hSize y hy S cut out grid site ω
    hloS hhiS (by rw [hFast]; exact hplateau) (by rw [hFast]; exact hCenter)
    (hcut.trans (congrArg physicalDispersionAdaptedCutoff hFast.symm))
    (M.symbol_eq.trans (congrArg physicalDressedDispersion hFast.symm)) hActive hp hNear hq hStop
    hZ hScale hz hDen hDenTerm (by rw [hFast]; exact hDet) (hFast ▸ hmu)
    (by rw [hFast]; exact hZeros) hDistinct hSum hθ hτ RQI Xuv hPoint hBall hRad hLocal
    hPhase hVfin hErr hBalanced hSeed hInv hShell hInvTerm M.ultravioletScalar Cuv
    (K * MP.C) (K₂ * MP.C)
  have hDensity' := hDensity.trans (hFactor K₂ hK₂)
  have hQuad' := hQuad.trans (hFactor K hK)
  obtain ⟨_, result⟩ := readTail hDensity' hUVscalar hQuad'
  obtain ⟨data, hplus, hminus, hmode₀, hmode₁, hFull, up, um, v, hAct, hAct_eq, hFourier⟩ := result
  refine ⟨S, hSame, hloS, hhiS, hStop, hScale, hNorm, ⟨data.plusZero, data.minusZero, ?_, data.plusMode, data.minusMode,
    data.plusMode_nearest, data.minusMode_nearest, data.modes_ne, data.prefactor, data.action,
    data.action_shape, ?_, ?_⟩, hplus, hminus, hmode₀, hmode₁, ?_, up, um, v, hAct, hAct_eq, ?_⟩
  · dsimp only [P] at hFast
    simpa only [hFast] using data.zeros
  · dsimp only [Cr, δ, D, P] at hFast ⊢
    rw [← hFast]
    exact data.prefactor_formula
  · rw [← hw]
    exact data.partition_formula
  · exact (congrArg (fun w' => S.polynomial A β ξ hT w' ∅ 0) hw.symm).trans hFull
  · obtain ⟨r, hr, hphase⟩ := hFourier
    refine ⟨r, hr, ?_⟩
    dsimp only [P] at hFast
    simpa only [hFast] using hphase

/-- Forget the polynomial while keeping the same stopped coordinates and
the same normalized datum in the original frame interface. -/
theorem LastModeSampledStoppedReadoutWithPolynomialAt.toFrame
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {F : DressedDispersionSourceExactZeroFamily}
    {w : NormalizedLiquidWeight} {M : LastModeSampledNormalizationMember F}
    {N₀ : ℕ} {lo : ℝ} {C : JetFlowConstants} {δ Cr Cu : ℝ}
    (h : LastModeSampledStoppedReadoutWithPolynomialAt hβ hξ w M N₀ lo C δ Cr Cu) :
    HmsosSampledStoppedReadoutWithFrameAt hβ hξ w M N₀ lo C δ Cr Cu := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro T hT hN y hy
  obtain ⟨S, hMember, hlo, hhi, hcut, hscale, hq, data, hplus, hminus, hm₀, hm₁, _, action⟩ :=
    h.2.2 T hT hN y hy
  exact ⟨S, hMember, hlo, hhi, hcut, hscale, hq, data, hplus, hminus, hm₀, hm₁, action⟩

/-- The uniform retained-polynomial family also supplies the original
normalization readout at that family. -/
theorem LastModeSampledStoppedReadoutsWithPolynomialFor.toFrame
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {Ready : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop}
    (h : LastModeSampledStoppedReadoutsWithPolynomialFor D W F lo Ready C δ Cr Cu) :
    HmsosSampledStoppedReadoutsWithFrameFor D W F lo Ready C δ Cr Cu := by
  filter_upwards [h] with β hβ hmem
  obtain ⟨N, hN⟩ := hβ hmem
  exact ⟨N, fun ξ hξ w M hM => (hN ξ hξ w M hM).toFrame⟩

end TiltedIsing.Impl.Transfer
