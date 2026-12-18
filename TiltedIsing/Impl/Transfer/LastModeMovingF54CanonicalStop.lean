-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedTreePrefix

public import TiltedIsing.Impl.Transfer.LastModeMovingF54CanonicalVacuum
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalSampledStop
import TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminalVacuum
import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarVacuumPrefix
import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalPrefix
import all TiltedIsing.Impl.Transfer.LastModeMovingCoefficientAssembly
import Mathlib.Tactic

/-! # Common stopped history for the terminal interaction and the vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem terminal_normalized_exp_of_shape
    (Q : Algebra 2)
    (hshape : Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1))
    (hne : grassmannScalarPart 2 Q ≠ 0) (a : Fin 2 → ℂ) :
    let z := grassmannScalarPart 2 Q
    let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ uPlus uMinus v : ℂ,
      (z⁻¹ • Q) * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal a)) =
        NormedSpace.exp ((a 0 + uPlus) • pair 0 0 + (a 1 + uMinus) • pair 1 1 +
          v • (pair 0 0 * pair 1 1)) ∧
      ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * ‖finiteVolumeConnectedInteraction (z⁻¹ • Q)‖ := by
  intro z C
  let K := bilinearForm 2 (Matrix.diagonal a)
  have hnil : IsNilpotent K := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hunit : grassmannScalarPart 2
      (z⁻¹ • (Q * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal a)))) = 1 := by
    let aug : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    have hK : aug (IsNilpotent.exp K) = 1 := by
      rw [IsNilpotent.map_exp hnil, isNilpotent_iff_eq_zero.mp (hnil.map aug), IsNilpotent.exp_zero]
    have hz : z = aug Q :=
      DFunLike.congr_fun (grassmannScalarPart_eq_augmentation 2) Q
    rw [map_smul, grassmannScalarPart_eq_augmentation]
    change z⁻¹ • aug (Q * IsNilpotent.exp K) = 1
    rw [map_mul, hK, mul_one, smul_eq_mul]
    rw [← hz, inv_mul_cancel₀ hne]
  obtain ⟨bp, bm, bw, heq, hb⟩ := lastMode_add_kinetic_of_terminal_shape Q hshape hne a z⁻¹
  have heq' : z⁻¹ • (Q * IsNilpotent.exp K) =
      NormedSpace.exp (bp • pair 0 0 + bm • pair 1 1 + (bw - bp * bm) • (pair 0 0 * pair 1 1)) := by
    rw [lastMode_exp_eq_of_coefficients]
    simpa only [hunit, one_smul] using heq
  refine ⟨bp - a 0, bm - a 1, bw - bp * bm, ?_, hb⟩
  have hp : a 0 + (bp - a 0) = bp := by abel
  have hm : a 1 + (bm - a 1) = bm := by abel
  rw [smul_mul_assoc, heq', hp, hm]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical winding comparison and terminal integration give the
normalized connected action and the total vacuum error on the same
physical prefix of length S.J + 1. The vacuum error includes the
logarithm of the terminal Gaussian scalar. The planar readouts enter
through the canonical winding comparison. The terminal kinetic budget
follows from the same causal ratios and the uniform differential
bound of the selected family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54CausalGridTerminalMoment_of_canonicalInput_and_historyBounds
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 1 ≤ Imax) (hP : 0 < cPlanar)
    (C : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (huv M₀ B : ℝ) (hUV : 0 < huv) (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (ratioCap : ℝ) (hRatioCap : 0 ≤ ratioCap)
    (flowCap decay : ℝ) (hDecay : 0 ≤ decay) :
    ∃ K Cvac Cbulk Cterminal Ccoeff ε : ℝ,
      0 ≤ K ∧ 0 < Cvac ∧ 0 ≤ Cbulk ∧ 0 ≤ Cterminal ∧ 0 ≤ Ccoeff ∧ 0 < ε ∧
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar) {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (_hbudget : LastModeF54ShellBudgetAt M H lo C)
      {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    let J := S.J + 1
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
    (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff M.infrared J (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
    ∀ (ω : Fin S.discarded → Fin 2),
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    (∀ j, |Z (j + 1) / Z j - 1| ≤ ratioCap * δ ^ 2) →
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (_W : RenormalizedQuasiparticleInteraction) (U₀ : FiniteVolumeJetChart Γ)
      (η : ℝ),
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
            (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1),
    let Dh := criticalHalfCutoff D
    let Hflow := M.bulk.flow.history
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let P := sourceCriticalPrescribedHistory Hflow (fun j => 1 + (R.z (j + 1) : ℂ))
    let gM := M.bulk.normalizedShells
    let history := M.bulk.prescribedHistory
    let causal := criticalCausalShells Dh full R.z R.Z false
    Z = R.Z → gM = causal → history = criticalOuterHistory P →
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) Hflow →
    V.PhysicalReal → SourceCriticalHistoryReal Hflow →
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D gM
    let input j := G.flowInput D.shell history V j
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (gM j))
      D.shell history V J η δ →
    (∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
      |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - M.bulk.flow.lambdaLimit| ≤
        flowCap * δ * (((2 : ℝ) ^ (-decay)) ^ j)) →
    |M.bulk.flow.lambdaLimit| ≤ flowCap * δ →
    V.FiniteAt C.κ C.ρ (s 0) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
      ENNReal.ofReal (3 * C.cS * δ) →
    0 ≤ δ → δ ≤ ε →
    (∀ j, (input j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤ ENNReal.ofReal (M₀ * δ)) →
    ∀ (hbare : (input 0).FiniteAt κ C.ρ (s 0)),
    ‖U₀ - (input 0).periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hbare‖ ≤ B * δ * Real.exp (-huv * Real.sqrt (T.scale * s 0)) →
    WitnessGridChartBalanced U₀ →
    ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff D 0 (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    ∀ X : Algebra d, project X = project (IsNilpotent.exp (read 0 U₀)) →
    ∃ sampled rawBulk : ℕ → FiniteVolumeJetChart Γ,
    let shift j := sampled (j + 1) - rawBulk j
    let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let vac j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) cGram r (input j)
    let Zstop := (M.bulk.referenceNormalization S.J : ℂ)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Zstop * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Zstop * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let gStop i := eigen (ω i) (q₀ i)
    let discarded := Finset.univ.filter (fun i => gStop i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let terminalEmbedding := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let k := discarded.card + 2
    let r := (Real.sqrt (T.scale : ℝ) : ℂ)
    let invField := (M.torusHistory.fieldScale S.J)⁻¹
    let Y := ExteriorAlgebra.map
      ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction terminalEmbedding)) (read J (U J))
    let Y' := ExteriorAlgebra.map (invField • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    let terminal := finiteVolumeShellMoment (Matrix.diagonal (fun i => gStop (e i) / (T.scale : ℂ)))
      (lastModeGridRestriction (Fin.castAdd 2 : Fin discarded.card → Fin k))
      (lastModeGridRestriction (Fin.natAdd discarded.card : Fin 2 → Fin k))
      (IsNilpotent.exp Y')
    let terminalScalar := grassmannScalarPart 2 terminal
    let logVac := ∑ j ∈ Finset.range J, ∑' r, vac j r
    let planarCorrection : ℕ → Algebra d
      | 0 => 0
      | j + 1 =>
        let scale := infraredScale Dh.shell (j + 1)
        let output := (coefficientRgSampledIntegratedKernel D causal (criticalOuterHistory P) V (j + 1)).localReadout scale
        let K := (JetKernel.localize Dh.shell.p scale (P.localCoefficients (j + 1))).add
          ((JetKernel.localize Dh.shell.p scale output).smul (-1))
        bilinearForm d (Matrix.diagonal fun i =>
          K.symbol 1 (jetQuadraticLabels (grid i).1) (fun _ => q i))
    let planarLogVac := ∑ j ∈ Finset.range J, ∑' r,
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (cov j) (f j)
        (read j (U j) + planarCorrection j) r)
    let remainder := logVac - (rgTorusVolume T : ℂ) * Δvac + Complex.log terminalScalar
    let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) Zstop
    let stopped := lastModeCausalGridMoment D Γ θ grid Z (fun j => Z (j + 1) / Z j - 1)
      (fun j => Real.sqrt (Z j / Z (j + 1))) S.J (Finset.univ.image e₀) select
      (Real.sqrt (T.scale : ℝ)) X
    (∀ j < J, WitnessGridChartBalanced (shift j) ∧
      let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D (j + 1) (q i) ≠ 0)
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        (read (j + 1) (shift j)) = 0) ∧
    ‖Y'‖ ≤ K * δ ∧ IsNilpotent Y' ∧
    (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      (let order := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
        hρ (hs j) (ζ j) (U j + A j)
       Summable (fun r => ‖order r‖)) ∧ Summable (fun r => ‖vac j r‖)) ∧
    ‖Δvac‖ ≤ Cbulk * δ ∧
    planarLogVac = logVac ∧
    ‖logVac - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ ∧
    (‖terminalScalar - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log terminalScalar) = terminalScalar ∧
      ‖Complex.log terminalScalar‖ ≤ Cterminal * δ) ∧
    terminalScalar ≠ 0 ∧
    ‖finiteVolumeConnectedInteraction (terminalScalar⁻¹ • terminal)‖ ≤ Cterminal * δ ∧
    ‖remainder‖ ≤ (Cvac + Cterminal) * δ ∧
    stopped = Complex.exp ((rgTorusVolume T : ℂ) * Δvac + remainder) •
        (terminalScalar⁻¹ • terminal) ∧
    ∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ Ccoeff * δ ∧
      stopped * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
        Complex.exp ((rgTorusVolume T : ℂ) * Δvac + remainder) •
          NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 + (bare 1 + uMinus) • pair 1 1 +
            v • (pair 0 0 * pair 1 1)) := by
  obtain ⟨_, _, L, _, _, hL, hdiff⟩ := lastMode_uniformActiveDispersion_bounds F
  let Mkin := 2 * C.ρ ^ 2 * ratioCap * (4 * L)
  have hkin : 0 ≤ Mkin := by dsimp only [Mkin]; positivity
  obtain ⟨Kwind, Cvac, Cbulk, εvac, rate, amplitude, mass, hKwind, hCvac, hCbulk,
    hεvac, hrate, hamp, hmass, hVac⟩ :=
    lastMode_f54StoppedVacuum_of_canonicalInput F H lo hi Imax cPlanar hH hlo hhi hI hP
      C hGram huv M₀ Mkin B hUV hM₀ hkin hB hcalc
  obtain ⟨K, εterm, hK, hεterm, hTerm⟩ :=
    lastMode_f54SampledTerminalMoment_of_shellComparison F H lo hi hH hlo hhi C
      rate (rate / 2) mass amplitude (half_pos hrate) (half_lt_self hrate) hmass hamp
  obtain ⟨εcov, ηterm, Clog, hεcov, hηterm, hClog, hLog⟩ :=
    lastMode_f54TerminalScalar_and_action_of_boundedReadout F hH hhi
  obtain ⟨εread, hεread, hRead⟩ := lastMode_f54CausalReadouts_at_positiveStop_of_historyBounds C hcalc
  let cap := max 1 (max ratioCap flowCap)
  have hcap : 1 ≤ cap := le_max_left _ _
  let δread := εread / (2 * cap)
  have hδread : 0 < δread := div_pos hεread (by linarith)
  let δnorm := ηterm / (2 * (K + 1))
  let δcov := min εcov (1 / 2) / (ratioCap + 1)
  have hδnorm : 0 < δnorm := div_pos hηterm (by positivity)
  have hδcov : 0 < δcov := div_pos (lt_min hεcov (by norm_num)) (by positivity)
  let Cread := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  have hCread : 0 ≤ Cread := by dsimp only [Cread]; positivity
  refine ⟨K, Cvac, Cbulk, Clog * K, Cread * (Clog * K),
    min (min (min εvac εterm) (min 1 (min δnorm δcov))) δread,
    hK, hCvac, hCbulk, mul_nonneg hClog.le hK, mul_nonneg hCread (mul_nonneg hClog.le hK),
    lt_min (lt_min (lt_min hεvac hεterm) (lt_min one_pos (lt_min hδnorm hδcov))) hδread, ?_⟩
  intro a β δ w Dk M hphys hcut hbudget T y S hshape hsize J θ hloStop hhiStop hq hplateau hnear ω Γ
    D Z hRatio g t τ s ζ κ cGram hρ hs hτ d m grid site W U₀ η A χ phase hphase Dh Hflow full reference
    V R P gM history causal hZ hg hhistory hstep hV hHflow G input hflow hhist hlim hVfin hVtrim hδ hsmall
    hnorm hbare hinit hU₀ hInv hShell read q active project X hX
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hflowSmall := (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hlogSmall := (hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := hlogSmall.trans (min_le_left _ _)
  have hδn : δ ≤ δnorm :=
    hlogSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ δcov :=
    hlogSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδSq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hcapFlow : flowCap ≤ cap := (le_max_right _ _).trans (le_max_right _ _)
  have hcapRatio : ratioCap ≤ cap := (le_max_left _ _).trans (le_max_right _ _)
  have hsmallRead : 2 * cap * δ ≤ εread := by
    have hh := (le_div_iff₀ (show 0 < 2 * cap by linarith)).mp
      (hsmall.trans (min_le_right _ _))
    simpa only [mul_comm] using hh
  have hRatioRead (j : ℕ) : |Z (j + 1) / Z j - 1| ≤ 2 * cap * δ := by
    refine (hRatio j).trans ((mul_le_mul_of_nonneg_left hδSq hRatioCap).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [hcap, hcapRatio]) hδ
  have hreadouts := hRead M W H lo cap decay hcap hDecay hsmallRead hbudget
    (fun j => (hhist j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcapFlow hδ) (by positivity)))
    (hlim.trans (mul_le_mul_of_nonneg_right hcapFlow hδ))
    hRatioRead hZ hg hhistory hVfin hVtrim S
  have hRatioCapSmall : ratioCap * δ ^ 2 ≤ min εcov (1 / 2) := by
    have he := (le_div_iff₀ (show 0 < ratioCap + 1 by positivity)).mp hδc
    calc
      ratioCap * δ ^ 2 ≤ ratioCap * δ := mul_le_mul_of_nonneg_left hδSq hRatioCap
      _ ≤ (ratioCap + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      _ ≤ _ := by simpa only [mul_comm] using he
  have hRatioSmall (j : ℕ) (_ : j < S.J) : |Z (j + 1) / Z j - 1| ≤ εcov :=
    (hRatio j).trans (hRatioCapSmall.trans (min_le_left _ _))
  have hterminal : ‖A J‖ ≤ Mkin * δ := by
    let z := M.torusHistory.z (S.J + 1)
    have hz : ‖z‖ ≤ ratioCap * δ ^ 2 := by
      change ‖(Z (S.J + 1) : ℂ) / (Z S.J : ℂ) - 1‖ ≤ _
      rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hRatio S.J
    have hsmallZ : ‖z‖ ≤ 1 / 2 := hz.trans (hRatioCapSmall.trans (min_le_right _ _))
    have hslope : (∑ ν : Fin 2, ∑ a : Fin 2,
        ‖linearDispersion D.shell ν (if a = 0 then (1, 0) else (0, 1))‖) ≤ 4 * L := by
      calc
        _ ≤ ∑ _ν : Fin 2, ∑ _a : Fin 2, L := by
          refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun a _ => ?_
          let k : ℝ × ℝ := if a = 0 then (1, 0) else (0, 1)
          have hk : ‖k‖ = 1 := by dsimp only [k]; split_ifs <;> norm_num [Prod.norm_def]
          change ‖D.shell.differential ν k‖ ≤ L
          exact ((D.shell.differential ν).le_opNorm k).trans
            (by rw [hk, mul_one]; exact (hdiff _ M hphys ν 0).2.1)
        _ = 4 * L := by simp; ring
    change ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s (S.J + 1)) hρ (hs (S.J + 1))
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (S.J + 1))
        (z / (1 + z)))‖ ≤ _
    apply (witnessGridChartAlternating_norm_le Γ τ hτ _ _ _ hρ (hs (S.J + 1)) _).trans
    apply (M.causalOutputCorrection_norm_le Γ τ hτ κ C.ρ hρ S.J ratioCap hsmallZ hz).trans
    calc
      _ ≤ Mkin * δ ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hslope (by positivity)) (sq_nonneg _)
      _ ≤ Mkin * δ := mul_le_mul_of_nonneg_left hδSq hkin
  obtain ⟨sampled, rawBulk, _, hShift, hIncoming, hStop, hUVchart, hError, _, hOrders, hDensity, hVacuum⟩ :=
    hVac a M hphys hcut hbudget T hshape hsize θ hθ S.J hloStop hhiStop hτ grid site W U₀ η
      hphase hZ hg hhistory hstep hV hHflow hflow hreadouts hδ
      (hflowSmall.trans (min_le_left _ _)) hnorm hterminal hbare hinit hU₀ hInv hShell
  obtain ⟨hNorm, hNil, _, hTerminalShape, hMoment⟩ :=
    hTerm a M hphys hbudget S hshape hloStop hhiStop hq hplateau ω hτ grid site U₀ sampled rawBulk
      hU₀ (fun j hj => (hShift j hj).1) hδ (hflowSmall.trans (min_le_right _ _))
      hIncoming hStop hUVchart hError (fun j hj => (hShift j hj).2) X hX
  have hYsmall : K * δ < ηterm := by
    have he := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).mp hδn
    nlinarith only [he, hδ, hηterm]
  refine ⟨sampled, rawBulk, ?_⟩
  intro shift U cov f vac Δvac Zstop eigen e₀ q₀ gStop discarded e terminalEmbedding k r invField
    Y Y' select terminal terminalScalar logVac planarCorrection planarLogVac remainder bare stopped
  obtain ⟨hClose, hExp, hLogBound, hScalar, hAction⟩ :=
    hLog a M hphys S hshape hhiStop hnear hRatioSmall ω Y' hNil (hNorm.trans_lt hYsmall)
  have hsizeBound := mul_le_mul_of_nonneg_left hNorm hClog.le
  rw [← mul_assoc] at hsizeBound
  have hlogBound := hLogBound.trans hsizeBound
  have hactionBound := hAction.trans hsizeBound
  have hfactor : stopped = Complex.exp ((rgTorusVolume T : ℂ) * Δvac + remainder) •
      (terminalScalar⁻¹ • terminal) := by
    have he : (rgTorusVolume T : ℂ) * Δvac + remainder = logVac + Complex.log terminalScalar := by
      dsimp only [remainder]
      abel
    change stopped = Complex.exp logVac • terminal at hMoment
    change Complex.exp (Complex.log terminalScalar) = terminalScalar at hExp
    rw [hMoment, he, Complex.exp_add, hExp, smul_smul, mul_assoc, mul_inv_cancel₀ hScalar, mul_one]
  have hPlanar : planarLogVac = logVac :=
    M.causalKinetic_stoppedVacuumLog_eq_of_causalStep S.J Γ θ hθ grid κ C.ρ hρ U
      hτ hstep hZ
  refine ⟨hShift, hNorm, hNil, hOrders, hDensity, hPlanar, hVacuum, ⟨hClose, hExp, hlogBound⟩, hScalar,
    hactionBound, ?_, hfactor, ?_⟩
  · exact (norm_add_le _ _).trans ((add_le_add hVacuum hlogBound).trans_eq (add_mul _ _ _).symm)
  · obtain ⟨uPlus, uMinus, v, hPoly, hb⟩ :=
      terminal_normalized_exp_of_shape terminal hTerminalShape hScalar bare
    refine ⟨uPlus, uMinus, v, hb.trans ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hactionBound hCread
    · rw [hfactor, smul_mul_assoc, hPoly]

end TiltedIsing.Impl.Transfer
