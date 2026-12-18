-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSeedParity
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.LastModeF54SampledBulkScalar
import TiltedIsing.Impl.Transfer.LastModeFourierPhase
import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalReadout
import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCausalGrid
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedMoment
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledPhysicalReadout
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledInsertionBound
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import Mathlib.Tactic

/-! # The marked Berezin bound at the sampled canonical normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. A balanced insertion bounded by
`q` in the anchored norm uses the same signed stopped polynomial and
bulk vacuum scalar as the canonical normalization. All size and norm
constants in this estimate are fixed before the member, torus, twist,
anchor and insertion. The assumed finite vacuum prefix is the
zero-source prefix on the sampled member's shell multipliers. -/
theorem witnessMovingUnnormalizedInsertion_le_of_sampledCanonicalStop
    (H lo hi I cDen sMin sMax K Cuv Cv Cq Cdet B : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 0 ≤ I) (hcDen : 0 < cDen)
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hK : 0 ≤ K)
    (hCuv : 0 ≤ Cuv) (hCv : 0 ≤ Cv) (hCq : 0 ≤ Cq) (hCdet : 0 < Cdet) (hB : 0 ≤ B)
    (Cflow : JetFlowConstants) :
    ∃ δmax Cmark : ℝ, 0 < δmax ∧ 0 < Cmark ∧
    ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
      {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ F.tori} {y : Fin 3 → ℂ}
      {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀) (_hO : O.FlowIsCausal),
    O.initialInteraction.PhysicalReal →
    LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H lo Cflow →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    ∀ (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff) (c : ℝ) (_hc : c ≠ 0) {n d b : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (_site : Fin b ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (_hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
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
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    lo ≤ (T.scale : ℝ) * s J → (T.scale : ℝ) * s J ≤ hi →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff D (j + 1) q ≠ 0 →
      let L := linearDispersion D.shell ν q
      let E := localDispersion D.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cDen * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let P := sourceFastSetup S.family S.member
    let Dk := rgDressedFourierDispersion P
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    let detScale := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
    Cdet⁻¹ * detScale ≤ ‖ΔD‖ →
    ‖ΔD‖ ≤ Cdet * ((T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)) →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut c out j)‖)) →
    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    let jet (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet))
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j momentum
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let t j := Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1))
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (O.normalizedShells j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let L i := linearDispersion D.shell (grid i).1 (momentum i)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid
      (Cflow.κ / 2) Cflow.ρ (s j)
    ∀ (u : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    let hρ : 0 < Cflow.ρ := zero_lt_one.trans_le Cflow.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hτ (w : Fin 2) (l : ℤ × ℤ) : ‖τ w l‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) l * θ l‖ = 1
      rw [norm_mul, show ‖θ l‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ (Cflow.κ / 2) Cflow.ρ (s (j + 1)) hρ (hs (j + 1))
        (lastMode_causalLinearCorrectionChart Γ τ D.shell (Cflow.κ / 2) Cflow.ρ (s (j + 1))
          ((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))))
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, (Cflow.c₁ / Cflow.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (O.normalizedShells j)
      (Cflow.κ / 2) Cflow.ρ (s j) Cflow.cΓ hρ (hs j)
      ((O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (read j (u j + A j)) r)‖)) →
    (∀ j ≤ J, E j (history (dual X) j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (read j (u j)))) →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δmax → ‖u J‖ ≤ K * δ →
    let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i)))
    let volume : ℂ := rgTorusVolume T
    letI := jetF54SamplingKernel D
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (O.normalizedShells j) Cflow.ρ
      (s j) Cflow.cΓ r
      ((sourceRGIntegration D O.normalizedShells).flowInput D.shell O.prescribedHistory
        O.initialInteraction j)
    ∀ Δuv : ℂ,
    ‖C₀ - volume * Δuv‖ ≤ Cuv * δ →
    ‖vacuum J - volume * Δvac‖ ≤ Cv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      volume * lastMode_sampledQuadraticDensity D O.flow.history‖ ≤ Cq * δ →
    let bare (ν : Fin 2) :=
      let l := linearDispersion D.shell ν (S.q ν)
      (T.scale : ℂ) * (l + (localDispersion D.shell ν (S.q ν) - l) / (R.Z S.J : ℂ))
    (∀ ν, ‖bare ν‖ ≤ B) →
    let Δ := lastMode_sampledBulkScalar D O.initialInteraction O.flow.history Cflow.ρ Cflow.cΓ Δuv
    ∀ {α γ q : ℝ},
    Cflow.κ * Real.sqrt D.shell.dStar.val ≤ α → 2 * (Cflow.ρ * Real.sqrt D.shell.dStar.val) ≤ γ →
    ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
    HasBalancedMovingInsertionRepresentative cut y S.family S.member α γ x Q q →
    ‖witnessMovingUnnormalizedInsertion F β ξ T hT cut.cutoff.weights y S.family S.member Q‖ ≤
      Cmark * q * rgDeletedDeterminantNormalization T Dk Δ := by
  obtain ⟨η, Cmark, hη, hCmark, marked⟩ :=
    witnessEndpoint_sampledMarkedMoment_of_matchedVacuum H lo hi I cDen sMin sMax
      hH hlo hhi hI hcDen hsMin hsMax Cflow
  obtain ⟨ε, Ct, hε, hCt, terminal⟩ :=
    lastMode_sampledSignedReadout_of_stoppedPrefix H lo hi I cDen K hH hlo hhi hI hcDen hK Cflow
  let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  let Lpair := ‖pair (0 : Fin 2) 0‖ + ‖pair (1 : Fin 2) 1‖ + ‖(pair 0 0 * pair 1 1 : Algebra 2)‖
  let M := Lpair * (B + Cpair * Ct)
  let Cp := Cdet * Real.exp (Cuv + Cv + Cq + Ct)
  let Cbound := Cp * ‖(berezin 2).toContinuousLinearMap‖ * Real.exp M *
    ((1 + witnessLastModeBasisMass) * Cmark)
  have hCbound : 0 ≤ Cbound := by
    have hbasis : 0 ≤ witnessLastModeBasisMass := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [Cbound, Cp]
    positivity
  refine ⟨min 1 (min ε (η / (K + 1))), Cbound + 1, by positivity, by positivity, ?_⟩
  intro Ξ _ F β ξ T hT y D κ₀ ρ₀ O hO hReal hBudget hInv hMin hMax
    S cut c hc n d b out grid site ω hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop
    hShape J s R hLo hHi hScale hDen hDenTerm P Dk ΔD detScale hDetLower hDet hsum
    W C₀ φ jet X Γ θ τ momentum active E t C f L kinetic dual history read u vacuum hρ hs hτ A hu hSmallChart hOrder hVacuumLog hPrefix
    δ hδ hδmax hMass Lquad volume Δvac Δuv hUV hVac hQuad bare hBare Δ α γ q hα hγ x Q hQ
  let _ := jetF54SamplingKernel D
  have hCausal := hO
  obtain ⟨t₀, x₀, hCausal⟩ := hCausal
  obtain ⟨_, _, _, hHistory, _, hNormalization, hShells, hPrescribed, _⟩ := hCausal
  rw [← hHistory] at hNormalization hShells hPrescribed
  change O.referenceNormalization = R.Z at hNormalization
  change O.normalizedShells = criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false at hShells
  have hZ (j : ℕ) : 0 < R.Z j := hNormalization ▸ O.referenceNormalization_pos j
  have hRatio (j : ℕ) : |R.z (j + 1)| ≤ 1 / 4 := by
    have h := (hBudget.2.1 j).1
    change ‖(O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ) - 1‖ ≤ Cflow.ε₀ at h
    rw [hNormalization, (R.step j).2] at h
    have he : (↑(R.Z j * (1 + R.z (j + 1))) : ℂ) / ↑(R.Z j) - 1 = R.z (j + 1) := by
      rw [Complex.ofReal_mul, mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hZ j).ne'),
        Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
    rw [he, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans ((Cflow.epsilon_le.trans (min_le_left _ _)).trans (by norm_num))
  have hSmall : ‖u J‖ < η := by
    have hδ' := hδmax.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hK₁ : 0 < K + 1 := by positivity
    have hbudget := mul_le_mul_of_nonneg_left hδ' hK
    apply hMass.trans_lt
    calc
      K * δ ≤ K * (η / (K + 1)) := hbudget
      _ < η := by rw [← mul_div_assoc, div_lt_iff₀ hK₁]; nlinarith only [hη]
  have hΔD : ΔD ≠ 0 := by
    apply norm_pos_iff.mp
    exact (show 0 < Cdet⁻¹ * detScale by
      dsimp only [detScale]
      have hSize : (0 : ℝ) < T.scale := by exact_mod_cast T.scale.pos
      positivity).trans_le hDetLower
  have hγ₀ : 0 ≤ γ := (show 0 ≤ 2 * (Cflow.ρ * Real.sqrt D.shell.dStar.val) by positivity).trans hγ
  obtain ⟨k, outQ, Y, hY, hNorm, hpencil⟩ :=
    S.sampledMarkedPencil_eq_causalGridMoment_of_summable D O.flow.history ∅ cut c hc out grid ω
      hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop
      hγ₀ x Q hQ hZ hScale hDen hΔD hsum
  have hk : k ≤ d := by
    have ho := Nat.card_congr outQ
    have hg := Fintype.card_congr grid
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    change Nat.card (Fin (2 * k)) = Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) at ho
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at ho
    simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hg
    change d = 2 * Fintype.card ((ℤ × ℤ) ⧸ Γ) at hg
    change Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = Fintype.card ((ℤ × ℤ) ⧸ Γ) at he
    omega
  have hEven : GrassmannEven X := S.ultravioletGridSeed_even_of_summable β ξ hT cut c out φ jet hsum
  have hPlateauStop := hStop J le_rfl
  obtain ⟨z, rem, hMark, hz, hRem, _⟩ :=
    marked O hO hReal hBudget hInv hMin hMax S hShape hLo hHi hq hPlateauStop hNear
      (by rw [hNormalization]; exact hDenTerm) ω grid site X hEven u vacuum cut outQ Y hY hk x α γ q
      hα hγ hNorm hu hSmall hSmallChart hOrder hVacuumLog hPrefix
  obtain ⟨Y₂, hY₂ne, hY₂exp, hY₂log, hY₂act, hY₂shape, hY₂⟩ :=
    terminal D O.flow.history hInv hZ hRatio S hShape hLo hHi hq hPlateauStop hNear hDenTerm ω grid
      (u J) (hu J le_rfl) δ hδ (hδmax.trans ((min_le_right _ _).trans (min_le_left _ _))) hMass
      X (vacuum J) (by
        have h := hPrefix J le_rfl
        simp only [E, active, coefficientRgRetainedCutoffModes, history, C, f, t,
          hNormalization, hShells, J, kinetic, L, dual, read, s, momentum, τ, θ, Γ, R] at h
        convert h using 2)
  let markGrid := ExteriorAlgebra.map (lastModeSpatialGridMap y
    (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) outQ grid D.shell.p) Y
  let mask := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
  let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded
  let moment (a : ℂ) := lastModeCausalGridMoment D Γ θ grid R.Z (fun j => R.z (j + 1))
    (fun j => Real.sqrt (R.Z j / R.Z (j + 1))) S.J mask select (Real.sqrt (T.scale : ℝ))
      (X * (1 + a • markGrid))
  have hY₂eq : ∀ a, moment a = Complex.exp (vacuum J) • (Y₂ * (1 + a • (z • 1 + rem))) := by
    intro a
    have hz0 := hMark 0
    simp only [zero_smul, add_zero, mul_one, hNormalization] at hz0
    have hSame := hY₂.symm.trans hz0
    have hSame' := smul_right_injective (Algebra 2) (Complex.exp_ne_zero (vacuum J)) hSame
    have ha := hMark a
    simp only [hNormalization] at ha
    rw [← hSame'] at ha
    exact ha
  let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
  let factor := phase * ((R.Z S.J : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD
  have hVac' : ‖vacuum J - volume * (∑' j, ∑' r, witnessLastModePlanarVacuumOrder D
      (criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false j)
      Cflow.ρ (s j) Cflow.cΓ r
      ((sourceRGIntegration D (criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false)).flowInput
        D.shell (criticalOuterHistory (sourceCriticalPrescribedHistory O.flow.history
          (fun j => 1 + (R.z (j + 1) : ℂ)))) O.initialInteraction j))‖ ≤ Cv * δ := by
    simpa only [Δvac, hShells, hPrescribed] using hVac
  obtain ⟨err, up, um, v, herr, hcoeff, hnorm⟩ :=
    lastMode_sampledNormalizedAction_of_terminalBounds D O.initialInteraction O.flow.history
      Cflow.ρ Cflow.cΓ Δuv S.J volume (T.scale : ℂ) phase ΔD C₀ (vacuum J) Lquad Cuv Cv Cq Ct Ct δ
      bare Y₂ hY₂shape hY₂ne hY₂act (fun j _ => hZ j) hUV hVac' hQuad hY₂exp hY₂log
  let Pterm := phase * Complex.exp (volume * Δ) * ((T.scale : ℂ) ^ 2)⁻¹ * ΔD * Complex.exp err
  let action : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  let card := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
  let perm := (finCongr card.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
  let frame := lastModeMovingFieldChange T perm S.scale S.scale_ne
  let X₀ := witnessMovingIntegration T y S.family S.member
    (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT cut.cutoff.weights y (fun _ => 0)))
  have hzero : S.firstPolynomial F β ξ hT cut.cutoff.weights ∅ 0 = X₀ := by
    unfold X₀ LastModeMovingCoordinates.firstPolynomial
    congr 3
  have hPencil (a : ℂ) :
      lastModeMovingStoppedPolynomial T y S.family S.member card frame (X₀ * (1 + a • Q)) =
        (factor * Complex.exp (C₀ + Lquad)) •
          ((Complex.exp (vacuum J) • (Y₂ * (1 + a • (z • 1 + rem)))) *
            IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) := by
    rw [← hzero]
    have he := hpencil a
    dsimp only at he
    change _ = factor • (Complex.exp (C₀ + Lquad) •
      (moment a * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) at he
    rw [he, hY₂eq, smul_smul]
  have hZeroNorm :
      ((factor * Complex.exp (C₀ + Lquad)) * Complex.exp (vacuum J)) •
        (Y₂ * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) =
          Pterm • NormedSpace.exp action := by
    rw [mul_assoc, ← Complex.exp_add, add_right_comm C₀ Lquad (vacuum J)]
    exact hnorm
  have hRead := (witnessMovingUnnormalizedInsertion_eq_of_sampledPencil F β ξ hT
    cut.cutoff.weights y S.family S.member card frame Q (factor * Complex.exp (C₀ + Lquad))
      (Complex.exp (vacuum J)) z Pterm Y₂ rem action bare hPencil hZeroNorm).2
  have hδone := hδmax.trans (min_le_left _ _)
  have hErr : ‖err‖ ≤ Cuv + Cv + Cq + Ct :=
    herr.trans (mul_le_of_le_one_right (by positivity) hδone)
  have hPref :
      ‖Pterm‖ ≤ Cp * rgDeletedDeterminantNormalization T Dk Δ := by
    have hPhase : ‖phase‖ = 1 := by simp [phase, lastMode_fourierJacobian_norm]
    have hPrefFormula : IsLastModePrefactor Pterm T.scale (rgTorusVolume T) Δ (ΔD)
        (Cuv + Cv + Cq + Ct) := ⟨phase, err, hPhase, hErr, rfl⟩
    exact (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
      hDetLower hDet hPrefFormula).2
  have hcoeff' : ‖up‖ + ‖um‖ + ‖v‖ ≤ Cpair * Ct :=
    hcoeff.trans (mul_le_of_le_one_right (by dsimp [Cpair]; positivity) hδone)
  have hCN : 0 ≤ Cpair * Ct := by dsimp [Cpair]; positivity
  have hu' : ‖bare 0 + up‖ ≤ B + Cpair * Ct := (norm_add_le _ _).trans
    (add_le_add (hBare 0) (by linarith [norm_nonneg um, norm_nonneg v]))
  have hm' : ‖bare 1 + um‖ ≤ B + Cpair * Ct := (norm_add_le _ _).trans
    (add_le_add (hBare 1) (by linarith [norm_nonneg up, norm_nonneg v]))
  have hv' : ‖v‖ ≤ B + Cpair * Ct := by linarith [norm_nonneg up, norm_nonneg um]
  have hAct : ‖action‖ ≤ M := by
    dsimp only [action, M, Lpair]
    calc
      _ ≤ ‖(bare 0 + up) • pair (0 : Fin 2) 0‖ + ‖(bare 1 + um) • pair (1 : Fin 2) 1‖ +
          ‖v • (pair 0 0 * pair 1 1 : Algebra 2)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        simp only [norm_smul]
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add
          ((mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans_eq (mul_comm _ _))
          ((mul_le_mul_of_nonneg_right hm' (norm_nonneg _)).trans_eq (mul_comm _ _)))
          ((mul_le_mul_of_nonneg_right hv' (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hqn : 0 ≤ q := (show 0 ≤ singleInsertionNorm outQ α γ x Y by
    unfold singleInsertionNorm
    positivity).trans hNorm
  have hSize : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hRem' := hRem.trans (mul_le_of_le_one_right (mul_nonneg hCmark.le hqn)
    (by
      rw [← Real.rpow_zero (T.scale : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hSize (by norm_num)))
  have hM := (rgDeletedDeterminantNormalization_pos T Dk Δ).le
  exact (witnessInsertionCoefficient_le_of_stoppedReadout hM hPref (by dsimp [Cp]; positivity)
    hAct hz hRem' hRead).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hqn) hM)

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. A balanced insertion bounded by
`q` in the anchored norm uses the same signed stopped polynomial and
bulk vacuum scalar as the canonical normalization. All size and norm
constants in this estimate are fixed before the member, torus, twist,
anchor and insertion. The assumed finite vacuum prefix is the
zero-source prefix on the sampled member's shell multipliers. -/
theorem witnessMovingUnnormalizedInsertion_le_of_certifiedSampledStop
    (H lo hi I cDen sMin sMax K Cuv Cv Cq Cdet B : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 0 ≤ I) (hcDen : 0 < cDen)
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hK : 0 ≤ K)
    (hCuv : 0 ≤ Cuv) (hCv : 0 ≤ Cv) (hCq : 0 ≤ Cq) (hCdet : 0 < Cdet) (hB : 0 ≤ B)
    (Cflow : JetFlowConstants) :
    ∃ δmax Cmark : ℝ, 0 < δmax ∧ 0 < Cmark ∧
    ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
      {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ F.tori} {y : Fin 3 → ℂ}
      (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory) (MP : CoefficientRgMatchedFlowParameters),
    LastModeSampledTunedHistoryAt D V Hflow MP β → V.PhysicalReal →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, 0 < R.Z j) →
    LastModeSampledF54ShellBudget D g (fun j => 1 + (R.z (j + 1) : ℂ)) H lo Cflow →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    ∀ (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff) (c : ℝ) (_hc : c ≠ 0) {n d b : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (_site : Fin b ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (_hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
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
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell
    lo ≤ (T.scale : ℝ) * s J → (T.scale : ℝ) * s J ≤ hi →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff D (j + 1) q ≠ 0 →
      let L := linearDispersion D.shell ν q
      let E := localDispersion D.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cDen * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let P := sourceFastSetup S.family S.member
    let Dk := rgDressedFourierDispersion P
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    let detScale := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
    Cdet⁻¹ * detScale ≤ ‖ΔD‖ →
    ‖ΔD‖ ≤ Cdet * ((T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)) →
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (S.ultravioletSiteLog β ξ hT cut c out j)‖)) →
    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    let jet (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet))
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j momentum
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let t j := Real.sqrt (R.Z j / R.Z (j + 1))
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let L i := linearDispersion D.shell (grid i).1 (momentum i)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid
      (Cflow.κ / 2) Cflow.ρ (s j)
    ∀ (u : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    let hρ : 0 < Cflow.ρ := zero_lt_one.trans_le Cflow.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hτ (w : Fin 2) (l : ℤ × ℤ) : ‖τ w l‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) l * θ l‖ = 1
      rw [norm_mul, show ‖θ l‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ (Cflow.κ / 2) Cflow.ρ (s (j + 1)) hρ (hs (j + 1))
        (lastMode_causalLinearCorrectionChart Γ τ D.shell (Cflow.κ / 2) Cflow.ρ (s (j + 1))
          ((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))))
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, (Cflow.c₁ / Cflow.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j)
      (Cflow.κ / 2) Cflow.ρ (s j) Cflow.cΓ hρ (hs j)
      ((R.Z (j + 1) : ℂ) / (R.Z j : ℂ))
      (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (read j (u j + A j)) r)‖)) →
    (∀ j ≤ J, E j (history (dual X) j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (read j (u j)))) →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δmax → ‖u J‖ ≤ K * δ →
    let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i)))
    let volume : ℂ := rgTorusVolume T
    letI := jetF54SamplingKernel D
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) Cflow.ρ
      (s j) Cflow.cΓ r
      ((sourceRGIntegration D g).flowInput D.shell (criticalOuterHistory (sourceCriticalPrescribedHistory Hflow
          (fun j => 1 + (R.z (j + 1) : ℂ)))) V j)
    ∀ Δuv : ℂ,
    ‖C₀ - volume * Δuv‖ ≤ Cuv * δ →
    ‖vacuum J - volume * Δvac‖ ≤ Cv * δ →
    ‖Lquad + 2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      volume * lastMode_sampledQuadraticDensity D Hflow‖ ≤ Cq * δ →
    let bare (ν : Fin 2) :=
      let l := linearDispersion D.shell ν (S.q ν)
      (T.scale : ℂ) * (l + (localDispersion D.shell ν (S.q ν) - l) / (R.Z S.J : ℂ))
    (∀ ν, ‖bare ν‖ ≤ B) →
    let Δ := lastMode_sampledBulkScalar D V Hflow Cflow.ρ Cflow.cΓ Δuv
    ∀ {α γ q : ℝ},
    Cflow.κ * Real.sqrt D.shell.dStar.val ≤ α → 2 * (Cflow.ρ * Real.sqrt D.shell.dStar.val) ≤ γ →
    ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
    HasBalancedMovingInsertionRepresentative cut y S.family S.member α γ x Q q →
    ‖witnessMovingUnnormalizedInsertion F β ξ T hT cut.cutoff.weights y S.family S.member Q‖ ≤
      Cmark * q * rgDeletedDeterminantNormalization T Dk Δ := by
  obtain ⟨η, Cmark, hη, hCmark, marked⟩ :=
    witnessEndpoint_sampledMarkedMoment_of_certifiedVacuum H lo hi I cDen sMin sMax
      hH hlo hhi hI hcDen hsMin hsMax Cflow
  obtain ⟨ε, Ct, hε, hCt, terminal⟩ :=
    lastMode_sampledSignedReadout_of_stoppedPrefix H lo hi I cDen K hH hlo hhi hI hcDen hK Cflow
  let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  let Lpair := ‖pair (0 : Fin 2) 0‖ + ‖pair (1 : Fin 2) 1‖ + ‖(pair 0 0 * pair 1 1 : Algebra 2)‖
  let M := Lpair * (B + Cpair * Ct)
  let Cp := Cdet * Real.exp (Cuv + Cv + Cq + Ct)
  let Cbound := Cp * ‖(berezin 2).toContinuousLinearMap‖ * Real.exp M *
    ((1 + witnessLastModeBasisMass) * Cmark)
  have hCbound : 0 ≤ Cbound := by
    have hbasis : 0 ≤ witnessLastModeBasisMass := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [Cbound, Cp]
    positivity
  refine ⟨min 1 (min ε (η / (K + 1))), Cbound + 1, by positivity, by positivity, ?_⟩
  intro Ξ _ F β ξ T hT y D V Hflow MP hHistory hReal R Dh g hZ hBudget hInv hMin hMax
    S cut c hc n d b out grid site ω hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop
    hShape J s hLo hHi hScale hDen hDenTerm P Dk ΔD detScale hDetLower hDet hsum
    W C₀ φ jet X Γ θ τ momentum active E t C f L kinetic dual history read u vacuum hρ hs hτ A hu hSmallChart hOrder hVacuumLog hPrefix
    δ hδ hδmax hMass Lquad volume Δvac Δuv hUV hVac hQuad bare hBare Δ α γ q hα hγ x Q hQ
  let _ := jetF54SamplingKernel D
  have hRatios := witnessSampledCertifiedZ_ratio D Hflow hZ
  have hBudget' : LastModeSampledF54ShellBudget D g
      (fun j => (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)) H lo Cflow := by
    rw [hRatios]
    exact hBudget
  have hRatio (j : ℕ) : |R.z (j + 1)| ≤ 1 / 4 := by
    have h := (hBudget.2.1 j).1
    change ‖1 + (R.z (j + 1) : ℂ) - 1‖ ≤ Cflow.ε₀ at h
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans ((Cflow.epsilon_le.trans (min_le_left _ _)).trans (by norm_num))
  have hSmall : ‖u J‖ < η := by
    have hδ' := hδmax.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hK₁ : 0 < K + 1 := by positivity
    have hbudget := mul_le_mul_of_nonneg_left hδ' hK
    apply hMass.trans_lt
    calc
      K * δ ≤ K * (η / (K + 1)) := hbudget
      _ < η := by rw [← mul_div_assoc, div_lt_iff₀ hK₁]; nlinarith only [hη]
  have hΔD : ΔD ≠ 0 := by
    apply norm_pos_iff.mp
    exact (show 0 < Cdet⁻¹ * detScale by
      dsimp only [detScale]
      have hSize : (0 : ℝ) < T.scale := by exact_mod_cast T.scale.pos
      positivity).trans_le hDetLower
  have hγ₀ : 0 ≤ γ := (show 0 ≤ 2 * (Cflow.ρ * Real.sqrt D.shell.dStar.val) by positivity).trans hγ
  obtain ⟨k, outQ, Y, hY, hNorm, hpencil⟩ :=
    S.sampledMarkedPencil_eq_causalGridMoment_of_summable D Hflow ∅ cut c hc out grid ω
      hPlateau hCenter hCut hSymbol hActive hp hNear hq hStop
      hγ₀ x Q hQ hZ hScale hDen hΔD hsum
  have hk : k ≤ d := by
    have ho := Nat.card_congr outQ
    have hg := Fintype.card_congr grid
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    change Nat.card (Fin (2 * k)) = Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) at ho
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at ho
    simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hg
    change d = 2 * Fintype.card ((ℤ × ℤ) ⧸ Γ) at hg
    change Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = Fintype.card ((ℤ × ℤ) ⧸ Γ) at he
    omega
  have hEven : GrassmannEven X := S.ultravioletGridSeed_even_of_summable β ξ hT cut c out φ jet hsum
  have hPlateauStop := hStop J le_rfl
  obtain ⟨z, rem, hMark, hz, hRem, _⟩ :=
    marked D V Hflow MP β hHistory hReal hZ hBudget' hInv hMin hMax S hShape hLo hHi hq hPlateauStop hNear
      hDenTerm ω grid site X hEven u vacuum cut outQ Y hY hk x α γ q
      hα hγ hNorm hu hSmall hSmallChart hOrder hVacuumLog hPrefix
  obtain ⟨Y₂, hY₂ne, hY₂exp, hY₂log, hY₂act, hY₂shape, hY₂⟩ :=
    terminal D Hflow hInv hZ hRatio S hShape hLo hHi hq hPlateauStop hNear hDenTerm ω grid
      (u J) (hu J le_rfl) δ hδ (hδmax.trans ((min_le_right _ _).trans (min_le_left _ _))) hMass
      X (vacuum J) (by
        have h := hPrefix J le_rfl
        simp only [E, active, coefficientRgRetainedCutoffModes, history, C, f, t,
          J, kinetic, L, dual, read, s, momentum, τ, θ, Γ, R] at h
        convert h using 2)
  let markGrid := ExteriorAlgebra.map (lastModeSpatialGridMap y
    (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) outQ grid D.shell.p) Y
  let mask := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
  let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded
  let moment (a : ℂ) := lastModeCausalGridMoment D Γ θ grid R.Z (fun j => R.z (j + 1))
    (fun j => Real.sqrt (R.Z j / R.Z (j + 1))) S.J mask select (Real.sqrt (T.scale : ℝ))
      (X * (1 + a • markGrid))
  have hY₂eq : ∀ a, moment a = Complex.exp (vacuum J) • (Y₂ * (1 + a • (z • 1 + rem))) := by
    intro a
    have hz0 := hMark 0
    simp only [zero_smul, add_zero, mul_one] at hz0
    have hSame := hY₂.symm.trans hz0
    have hSame' := smul_right_injective (Algebra 2) (Complex.exp_ne_zero (vacuum J)) hSame
    have ha := hMark a
    dsimp only at ha
    rw [← hSame'] at ha
    exact ha
  let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
  let factor := phase * ((R.Z S.J : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD
  obtain ⟨err, up, um, v, herr, hcoeff, hnorm⟩ :=
    lastMode_sampledNormalizedAction_of_terminalBounds D V Hflow
      Cflow.ρ Cflow.cΓ Δuv S.J volume (T.scale : ℂ) phase ΔD C₀ (vacuum J) Lquad Cuv Cv Cq Ct Ct δ
      bare Y₂ hY₂shape hY₂ne hY₂act (fun j _ => hZ j) hUV hVac hQuad hY₂exp hY₂log
  let Pterm := phase * Complex.exp (volume * Δ) * ((T.scale : ℂ) ^ 2)⁻¹ * ΔD * Complex.exp err
  let action : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  let card := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
  let perm := (finCongr card.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
  let frame := lastModeMovingFieldChange T perm S.scale S.scale_ne
  let X₀ := witnessMovingIntegration T y S.family S.member
    (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT cut.cutoff.weights y (fun _ => 0)))
  have hzero : S.firstPolynomial F β ξ hT cut.cutoff.weights ∅ 0 = X₀ := by
    unfold X₀ LastModeMovingCoordinates.firstPolynomial
    congr 3
  have hPencil (a : ℂ) :
      lastModeMovingStoppedPolynomial T y S.family S.member card frame (X₀ * (1 + a • Q)) =
        (factor * Complex.exp (C₀ + Lquad)) •
          ((Complex.exp (vacuum J) • (Y₂ * (1 + a • (z • 1 + rem)))) *
            IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) := by
    rw [← hzero]
    have he := hpencil a
    dsimp only at he
    change _ = factor • (Complex.exp (C₀ + Lquad) •
      (moment a * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) at he
    rw [he, hY₂eq, smul_smul]
  have hZeroNorm :
      ((factor * Complex.exp (C₀ + Lquad)) * Complex.exp (vacuum J)) •
        (Y₂ * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) =
          Pterm • NormedSpace.exp action := by
    rw [mul_assoc, ← Complex.exp_add, add_right_comm C₀ Lquad (vacuum J)]
    exact hnorm
  have hRead := (witnessMovingUnnormalizedInsertion_eq_of_sampledPencil F β ξ hT
    cut.cutoff.weights y S.family S.member card frame Q (factor * Complex.exp (C₀ + Lquad))
      (Complex.exp (vacuum J)) z Pterm Y₂ rem action bare hPencil hZeroNorm).2
  have hδone := hδmax.trans (min_le_left _ _)
  have hErr : ‖err‖ ≤ Cuv + Cv + Cq + Ct :=
    herr.trans (mul_le_of_le_one_right (by positivity) hδone)
  have hPref :
      ‖Pterm‖ ≤ Cp * rgDeletedDeterminantNormalization T Dk Δ := by
    have hPhase : ‖phase‖ = 1 := by simp [phase, lastMode_fourierJacobian_norm]
    have hPrefFormula : IsLastModePrefactor Pterm T.scale (rgTorusVolume T) Δ (ΔD)
        (Cuv + Cv + Cq + Ct) := ⟨phase, err, hPhase, hErr, rfl⟩
    exact (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
      hDetLower hDet hPrefFormula).2
  have hcoeff' : ‖up‖ + ‖um‖ + ‖v‖ ≤ Cpair * Ct :=
    hcoeff.trans (mul_le_of_le_one_right (by dsimp [Cpair]; positivity) hδone)
  have hCN : 0 ≤ Cpair * Ct := by dsimp [Cpair]; positivity
  have hu' : ‖bare 0 + up‖ ≤ B + Cpair * Ct := (norm_add_le _ _).trans
    (add_le_add (hBare 0) (by linarith [norm_nonneg um, norm_nonneg v]))
  have hm' : ‖bare 1 + um‖ ≤ B + Cpair * Ct := (norm_add_le _ _).trans
    (add_le_add (hBare 1) (by linarith [norm_nonneg up, norm_nonneg v]))
  have hv' : ‖v‖ ≤ B + Cpair * Ct := by linarith [norm_nonneg up, norm_nonneg um]
  have hAct : ‖action‖ ≤ M := by
    dsimp only [action, M, Lpair]
    calc
      _ ≤ ‖(bare 0 + up) • pair (0 : Fin 2) 0‖ + ‖(bare 1 + um) • pair (1 : Fin 2) 1‖ +
          ‖v • (pair 0 0 * pair 1 1 : Algebra 2)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        simp only [norm_smul]
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add
          ((mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans_eq (mul_comm _ _))
          ((mul_le_mul_of_nonneg_right hm' (norm_nonneg _)).trans_eq (mul_comm _ _)))
          ((mul_le_mul_of_nonneg_right hv' (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hqn : 0 ≤ q := (show 0 ≤ singleInsertionNorm outQ α γ x Y by
    unfold singleInsertionNorm
    positivity).trans hNorm
  have hSize : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hRem' := hRem.trans (mul_le_of_le_one_right (mul_nonneg hCmark.le hqn)
    (by
      rw [← Real.rpow_zero (T.scale : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hSize (by norm_num)))
  have hM := (rgDeletedDeterminantNormalization_pos T Dk Δ).le
  exact (witnessInsertionCoefficient_le_of_stoppedReadout hM hPref (by dsimp [Cp]; positivity)
    hAct hz hRem' hRead).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hqn) hM)

end TiltedIsing.Impl.Transfer
