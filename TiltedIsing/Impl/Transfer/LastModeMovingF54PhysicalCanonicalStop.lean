-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54CanonicalStop
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalInitial
import TiltedIsing.Impl.Transfer.LastModeMovingCausalDualReadout
import Mathlib.Tactic

/-! # Stopping on the physical ultraviolet polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- The signed colour dual commutes with the literal causal grid moment
on the same character, with the same discarded mask and selected order.
The input may also contain a marked insertion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastModeCausalGridMoment_map_dual
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup HexCoord)
    (θ : AddChar HexCoord ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (Z z t : ℕ → ℝ) (J : ℕ) (discarded : Finset (Fin d)) (e : Fin 2 → Fin d)
    (scale : ℝ) (X : Algebra d) :
    lastModeCausalGridMoment D Γ θ grid Z z t J discarded e scale
        (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X) =
      ExteriorAlgebra.map (firstBulkDualGeneratorMap 2)
        (lastModeCausalGridMoment D Γ θ grid Z z t J discarded e scale X) :=
  lastMode_selectedShellHistory_dual _ _ _ _ _ _ X (J + 1)

/-- The undoing map is the inverse signed exchange on all generators. -/
private theorem physicalStop_undoDual {d : ℕ} (X : Algebra d) :
    ExteriorAlgebra.map (-firstBulkDualGeneratorMap d)
      (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X) = X := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h : (-firstBulkDualGeneratorMap d).comp (firstBulkDualGeneratorMap d) = LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * d))).ext
    intro j
    obtain ⟨a, rfl⟩ := (colorSumEquiv d).surjective j
    cases a with
    | inl i =>
        rw [Pi.basisFun_apply, colorSumEquiv_inl]
        change -(firstBulkDualGeneratorMap d (firstBulkDualGeneratorMap d (blackVector i))) =
          blackVector i
        rw [firstBulkDualGeneratorMap_black, firstBulkDualGeneratorMap_white, neg_neg]
    | inr i =>
        rw [Pi.basisFun_apply, colorSumEquiv_inr]
        change -(firstBulkDualGeneratorMap d (firstBulkDualGeneratorMap d (whiteVector i))) =
          whiteVector i
        rw [firstBulkDualGeneratorMap_white, map_neg, firstBulkDualGeneratorMap_black, neg_neg]
  rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]

private theorem physicalStop_undoPair {d : ℕ} (i : Fin d) :
    ExteriorAlgebra.map (-firstBulkDualGeneratorMap d) (pair i i) = pair i i := by
  change ExteriorAlgebra.map (-firstBulkDualGeneratorMap d)
    (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    LinearMap.neg_apply, LinearMap.neg_apply, firstBulkDualGeneratorMap_black,
    firstBulkDualGeneratorMap_white, neg_neg, map_neg, neg_mul, generator_anticommute, neg_neg]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem physicalStop_mapExp {d : ℕ} (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (Y : Algebra d) :
    let F : Algebra d →ₐ[ℂ] Algebra d := ExteriorAlgebra.map f
    F (NormedSpace.exp Y) = NormedSpace.exp (F Y) := by
  intro F
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) F F.toLinearMap.continuous_of_finiteDimensional Y
    (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Y 0)

set_option backward.isDefEq.respectTransparency false in
/-- Start the matched comparison from the compensated physical
ultraviolet exponential. Its active projection is supplied by the same
ultraviolet chart whose winding bound enters the vacuum and terminal
estimates (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54PhysicalGridTerminalMoment_of_ultravioletChart_and_historyBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A₀ : RGAdmissible Ξ)
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 1 ≤ Imax) (hP : 0 < cPlanar)
    (C : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (B₁ B₂ B₃ a₁ a₂ a₃ sMin sMax ηuv rate : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hηuv : 0 < ηuv)
    (hrate : 0 < rate) (hr₁ : rate < a₁) (hr₂ : rate < a₂)
    (hr₃ : rate / Real.sqrt H < a₃)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (ratioCap : ℝ) (hRatioCap : 0 ≤ ratioCap)
    (flowCap decay : ℝ) (hDecay : 0 ≤ decay) :
    ∃ Cvac Cbulk Cterminal Ccoeff ε : ℝ,
      0 < Cvac ∧ 0 ≤ Cbulk ∧ 0 ≤ Cterminal ∧ 0 ≤ Ccoeff ∧ 0 < ε ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → ∃ Nuv : ℕ,
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar) {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (_hbudget : LastModeF54ShellBudgetAt M H lo C)
      {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    Nuv ≤ T.scale → sourceFastSetup S.family S.member = M.physical →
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
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (W : RenormalizedQuasiparticleInteraction)
      (η : ℝ),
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
    (∀ j, (input j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤ ENNReal.ofReal (M₀ * δ)) →
    ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    sMin ≤ s 0 → s 0 ≤ sMax →
    ∀ (hpW : W.fermiPoint = D.shell.p),
    (∀ q, momentumNorm (D.A q) ≤ 2 * s 0 → momentumNorm q ≤ W.radius) →
    W.radius ≤ jetEnlargedSamplingRadius D 0 →
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 →
    ∀ (hVu : V.FiniteAt κ C.ρ (s 0)) (hβ : β ∈ A₀.betaRange)
      {ξ : Ξ} (hξ : ξ ∈ A₀.parameterRange) (hT : T ∈ A₀.tori) (cut : TorusFirstStepCutoff) (c : ℝ) {n : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    (∀ U, Summable (fun r => ‖(monomialBasis n).coord U (log r)‖)) →
    let L := S.ultravioletSignedSameGridChart β ξ hT cut c out D.shell.p κ C.ρ (s 0) hρ (hs 0)
    let raw := V.periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hVu
    let outer := witnessGridChartAlternating Γ τ hτ κ C.ρ (s 0) hρ (hs 0)
      (L + lastMode_compensatingChart Γ τ κ C.ρ (s 0) M.physical)
    ENNReal.ofReal ‖outer - raw‖ ≤ ENNReal.ofReal (((s 0) ^ 2)⁻¹ *
      (B₁ * Real.exp (-a₁ * Real.sqrt ((T.scale : ℝ) / H)) +
       B₂ * Real.exp (-a₂ * Real.sqrt ((T.scale : ℝ) / H)) + B₃ * Real.exp (-a₃ * (T.scale : ℝ)))) →
    let Q := ∑' r, log r
    let C₀ := grassmannScalarPart n Q
    let jet i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (Q - C₀ • 1) +
      bilinearForm d (Matrix.diagonal jet))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let stopped := lastModeCausalGridMoment D Γ θ grid Z (fun j => Z (j + 1) / Z j - 1)
      (fun j => Real.sqrt (Z j / Z (j + 1))) S.J (Finset.univ.image e₀) select
      (Real.sqrt (T.scale : ℝ)) X
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) cGram r (input j)
    let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)
    ‖Δvac‖ ≤ Cbulk * δ ∧
    ∃ logVac : ℂ, ∃ terminal : Algebra 2,
      let z := grassmannScalarPart 2 terminal
      ‖logVac - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ ∧
      Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ Cterminal * δ ∧
      stopped = Complex.exp logVac • terminal ∧
      ∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ Ccoeff * δ ∧
        stopped * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
          Complex.exp (logVac + Complex.log z) •
            NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 + (bare 1 + uMinus) • pair 1 1 +
              v • (pair 0 0 * pair 1 1)) := by
  let huv := rate / Real.sqrt (H * sMax)
  have hUV : 0 < huv := div_pos hrate (Real.sqrt_pos.2 (mul_pos hH hsMax))
  obtain ⟨_, Cvac, Cbulk, Cterm, Ccoeff, ε, _, hCvac, hCbulk, hCterm, hCcoeff, hε, hStop⟩ :=
    lastMode_f54CausalGridTerminalMoment_of_canonicalInput_and_historyBounds
      F H lo hi Imax cPlanar hH hlo hhi hI hP C hGram huv M₀ ηuv hUV hM₀ hηuv.le
      hcalc ratioCap hRatioCap flowCap decay hDecay
  refine ⟨Cvac, Cbulk, Cterm, Ccoeff, ε, hCvac, hCbulk, hCterm, hCcoeff, hε, ?_⟩
  intro δ hδ hsmall
  obtain ⟨Nuv, hInitial⟩ :=
    LastModeMovingCoordinates.f54PhysicalInitial_of_ultravioletChart (D := A₀) (δ := δ)
      C B₁ B₂ B₃ a₁ a₂ a₃ H sMin sMax ηuv rate hB₁ hB₂ hB₃ hH hsMin hsMax hηuv hδ
      hrate hr₁ hr₂ hr₃
  refine ⟨Nuv, ?_⟩
  intro a β w Dk M hphys hχ hbudget T y S hN hPhysical hshape hsize J θ hloStop hhiStop hq hplateau
    hnear ω Γ D Z hRatio g τ s κ cGram hρ hs hτ d m grid site W η χ phase hphase
    Dh Hflow full reference V R P gM history causal hZ hg hhistory hstep hV hHflow G input hflow
    hhist hlim hVfin hVtrim hnorm hInv hShell hMin hMax hpW hball hrad hlocal hVu
    hβ ξ hξ hT cut c n out log φ hlog L raw outer herr Q C₀ jet X
  obtain ⟨hbare, hBalanced, hProject, hInit⟩ :=
    hInitial M hβ hξ hT S hN hPhysical hχ cut c out grid hMin hMax W hpW hball hrad P hhistory
      hlocal hτ hphase J η hflow hVu hlog herr
  let bulk := (input 0).periodizedChart Γ phase hphase κ C.ρ (s 0)
    (half_pos C.κ_pos).le hρ (hs 0) hbare
  let U₀ := outer + (bulk - raw)
  let dual (n : ℕ) := ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
  let undo := ExteriorAlgebra.map (-firstBulkDualGeneratorMap 2)
  have hDualComp : dual d (bilinearForm d (Matrix.diagonal jet)) =
      bilinearForm d (Matrix.diagonal jet) := by
    have he : bilinearForm d (Matrix.diagonal jet) = ∑ i, jet i • pair i i := by
      simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
    simp only [he, dual, map_sum, map_smul, firstBulkDualGeneratorMap_pair]
  have hX : dual d X = NormedSpace.exp
      (ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) (Q - C₀ • 1) +
        bilinearForm d (Matrix.diagonal jet)) := by
    rw [show dual d X = ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X from rfl]
    dsimp only [X]
    rw [physicalStop_mapExp, map_add, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rw [show ExteriorAlgebra.map (firstBulkDualGeneratorMap d) (bilinearForm d (Matrix.diagonal jet)) =
      _ from hDualComp]
  intro e₀ select stopped Δvac bare
  rw [← hX] at hProject
  obtain ⟨_, _, hRead⟩ := hStop a M hphys hχ hbudget S hshape hsize hloStop hhiStop hq hplateau hnear ω hRatio hτ
      grid site W U₀ η hphase hZ hg hhistory hstep hV hHflow hflow hhist hlim hVfin hVtrim
      hδ.le hsmall hnorm hbare hInit hBalanced hInv hShell (dual d X) hProject
  dsimp only at hRead
  obtain ⟨_, _, _, _, hDensity, hPlanar, hVac, hLog, hScalar, _, _, hFactor, uPlus, uMinus, v, hCoeff, hExp⟩ :=
    hRead
  let signed := lastModeCausalGridMoment D Γ θ grid Z (fun j => Z (j + 1) / Z j - 1)
      (fun j => Real.sqrt (Z j / Z (j + 1))) S.J (Finset.univ.image e₀) select
      (Real.sqrt (T.scale : ℝ)) (dual d X)
  have hsigned : signed = dual 2 stopped :=
    lastModeCausalGridMoment_map_dual D Γ θ grid Z _ _ S.J _ select _ X
  change signed = _ at hFactor
  change signed * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
    _ • NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 + (bare 1 + uMinus) • pair 1 1 +
      v • (pair 0 0 * pair 1 1)) at hExp
  have hcancel (a b c : ℂ) : a + (b - a + c) = b + c := by abel
  rw [hcancel, ← hPlanar, hsigned] at hFactor hExp
  rw [← hPlanar] at hVac
  have hUndoScalar (Y : Algebra 2) : grassmannScalarPart 2 (undo Y) = grassmannScalarPart 2 Y := by
    rw [grassmannScalarPart_eq_augmentation]
    let aug : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    change (aug.comp undo) Y = aug Y
    congr 1
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [undo, aug, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.algebraMapInv]
  have hUndoBare : undo (bilinearForm 2 (Matrix.diagonal bare)) =
      bilinearForm 2 (Matrix.diagonal bare) := by
    have he : bilinearForm 2 (Matrix.diagonal bare) = ∑ i, bare i • pair i i := by
      simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
    simp only [he, undo, map_sum, map_smul, physicalStop_undoPair]
  have hUndoBareExp : undo (IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) =
      IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) := by
    rw [IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩ undo, hUndoBare]
  have hUndo (Y : Algebra 2) : undo (dual 2 Y) = Y := physicalStop_undoDual Y
  have hf := congrArg undo hFactor
  have he := congrArg undo hExp
  simp only [hUndo, map_smul] at hf
  rw [map_mul, hUndo, hUndoBareExp, map_smul] at he
  rw [show ∀ Y : Algebra 2, undo (NormedSpace.exp Y) = NormedSpace.exp (undo Y) from
    physicalStop_mapExp _] at he
  simp only [map_add, map_smul, map_mul, show ∀ i : Fin 2, undo (pair i i) = pair i i from
    physicalStop_undoPair] at he
  have restoreFactor (Y : Algebra 2) (L : ℂ) :
      let z := grassmannScalarPart 2 Y
      Complex.exp (Complex.log z) = z →
      z ≠ 0 →
      stopped = Complex.exp (L + Complex.log z) • (z⁻¹ • undo Y) →
      stopped = Complex.exp L • undo Y := by
    intro z hlog hz h
    rw [h, Complex.exp_add, hlog, smul_smul, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hf' := restoreFactor _ _ hLog.2.1 hScalar hf
  refine ⟨hDensity, _, _, hVac, ?_, ?_, hf', uPlus, uMinus, v, hCoeff, ?_⟩
  · rw [hUndoScalar]
    exact hLog.2.1
  · rw [hUndoScalar]
    exact hLog.2.2
  · rw [hUndoScalar]
    exact he

end TiltedIsing.Impl.Transfer
