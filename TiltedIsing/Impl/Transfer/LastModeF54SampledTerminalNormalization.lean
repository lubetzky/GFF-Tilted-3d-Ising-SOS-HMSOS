-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalPolynomial
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # The physical sampled terminal readout and normalization on one stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The finite prefix starts on the signed grid. Its initial exponential
is the dual of the unsigned exponential in the literal Berezin polynomial.
The diagonal compensation has the same sign under this map (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledDualSeed_eq {n d : ℕ} (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (W : Algebra n) (z : ℂ) (a : Fin d → ℂ) :
    ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
      (NormedSpace.exp (𝔸 := Algebra d) (ExteriorAlgebra.map φ (W - z • 1) +
        bilinearForm d (Matrix.diagonal a))) =
    NormedSpace.exp (𝔸 := Algebra d) (ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (W - z • 1) +
      bilinearForm d (Matrix.diagonal a)) := by
  classical
  let dual : Algebra d →ₐ[ℂ] Algebra d := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
  have hdiag : dual (bilinearForm d (Matrix.diagonal a)) = bilinearForm d (Matrix.diagonal a) := by
    have h : bilinearForm d (Matrix.diagonal a) = ∑ i, a i • pair i i := by
      simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
    simp only [h, dual, map_sum, map_smul, firstBulkDualGeneratorMap_pair]
  have hexp (Y : Algebra d) : dual (NormedSpace.exp Y) = NormedSpace.exp (𝔸 := Algebra d) (dual Y) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) dual dual.toLinearMap.continuous_of_finiteDimensional Y
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Y 0)
  change dual _ = _
  rw [hexp, map_add, hdiag]
  change NormedSpace.exp ((dual.comp (ExteriorAlgebra.map φ)) _ + _) = _
  rw [ExteriorAlgebra.map_comp_map]

set_option backward.isDefEq.respectTransparency false in
/-- The signed finite prefix and literal stopped polynomial give the empty-source
readout, with one terminal activity threshold and one terminal bound. The same
deleted pair, kinetic coefficients and vacuum history appear in the prefactor
and the polynomial (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalNormalization_of_retainedFactorization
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
    hsum).2 hβ hξ hy hmu
  let e := grid.symm ∘ S.discardedGridEmbedding ω
  let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
    Fin.natAdd S.discarded
  let M := lastModeCausalGridMoment P₀ Γ θ grid R.Z (fun j => R.z (j + 1))
    t S.J (Finset.univ.image e) sel (Real.sqrt (T.scale : ℝ)) X
  let pref := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    ((R.Z S.J : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD
  let Q := IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))
  change M = Complex.exp Lvac • Y₂ at hY
  change _ = berezin 2 (pref • (Complex.exp (C₀ + Lquad) • (M * Q))) at hpoly
  have hexp : Complex.exp (C₀ + Lquad) * Complex.exp Lvac =
      Complex.exp (C₀ + Lvac + Lquad) := by
    rw [← Complex.exp_add, add_right_comm C₀ Lquad Lvac]
  have hpart :
      rgBerezin D β hβ ξ hξ T hT cut.cutoff.weights y hy.1 (fun _ => 0) =
        berezin 2 ((pref * Complex.exp (C₀ + Lvac + Lquad)) • (Y₂ * Q)) := by
    simpa only [hY, smul_mul_assoc, smul_smul, mul_assoc, hexp] using hpoly
  have hp' := lastMode_sampledCanonicalReadout_of_stoppedPolynomial hβ hξ hT hy cut.cutoff.weights
    S P₀ V₀ Hflow Dk hzeros hNear hne C.ρ C.cΓ Δuv C₀ Lvac Lquad Cuv Cv Cq Ct Ct δ Y₂
    hYshape hY₀ hYact hYexp hYlog (fun j _ => hZ j) hu hv hquad
  exact hp' hpart

end TiltedIsing.Impl.Transfer
