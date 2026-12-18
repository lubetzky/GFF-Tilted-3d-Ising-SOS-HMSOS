-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaPhysicalSteps
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalQuadraticBulkError
public import TiltedIsing.Impl.Transfer.LastModeMovingF54CausalMoment
public import TiltedIsing.Impl.Transfer.LastModeMovingQuadrature
import all TiltedIsing.Impl.Transfer.LastModeMovingQuadrature
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.Transfer.LastModeMovingVacuum
import TiltedIsing.Impl.Transfer.WitnessLastModeNormalizationCancellation
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalAction
import TiltedIsing.Impl.Transfer.LastModeMovingSelectedKinetic
import TiltedIsing.Impl.Transfer.LastModeMovingUniformPrefixDenominators
import Mathlib.Tactic

/-! # Physical chart readout of the zero-source formula steps -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

/-- Restrict the quadratic logarithm to the actual discarded-mode array.
The complementary grid terms have cutoff zero and contribute zero. -/
private theorem causalGridLog_eq_discardedLog
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Z z : ℕ → ℝ) (j : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let L ν := linearDispersion D.shell ν
    let R ν q := localDispersion D.shell ν q - L ν q
    (∑ i, Complex.log (1 + (z j : ℂ) *
        (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff D (j + 1) (q i) : ℂ) else 0) *
        L (grid i).1 (q i) / (L (grid i).1 (q i) + R (grid i).1 (q i) / (Z j : ℂ)))) =
      ∑ i, Complex.log (1 + (z j : ℂ) * (adaptedInfraredCutoff D (j + 1) (x i) : ℂ) *
        L (ω i) (x i) / (L (ω i) (x i) + R (ω i) (x i) / (Z j : ℂ))) := by
  classical
  intro Γ τ e q x L R
  let f i := Complex.log (1 + (z j : ℂ) * (adaptedInfraredCutoff D (j + 1) (q i) : ℂ) *
    L (grid i).1 (q i) / (L (grid i).1 (q i) + R (grid i).1 (q i) / (Z j : ℂ)))
  have he : Function.Injective e := grid.symm.injective.comp (S.discardedGridEmbedding ω).injective
  calc
    _ = ∑ i ∈ Finset.univ.image e, f i := by
      have hfilter : Finset.univ.image e = Finset.univ.filter (fun i => i ∈ Finset.univ.image e) := by
        ext i
        simp
      conv_rhs => rw [hfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ Finset.univ.image e
      · simp only [hi, if_true, f]
      · simp only [hi, if_false, mul_zero, zero_mul, zero_div, add_zero, Complex.log_one]
    _ = ∑ i, f (e i) := Finset.sum_image (fun _ _ _ _ h => he h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hg : grid (e i) = S.discardedGridEmbedding ω i := grid.apply_symm_apply _
      have hx : q (e i) = x i := by
        dsimp only [q, x]
        rw [hg, S.discardedGridEmbedding_momentum]
      simp only [f, hx, hg]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Apply the action and quadrature readouts to one grid moment at the
physical character. The discarded mode flavours are selected once for
both uses. The bulk scalar is set before the torus and finite source set
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sourceFormulaSteps_of_physicalGridTerminalReadout
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    (F₀ : DressedDispersionSourceExactZeroFamily) {H lo hi E : ℝ}
    (hH : 0 < H) (hlo : 0 < lo) (hE : 0 ≤ E) :
    ∃ ε Kq Bq : ℝ, ∃ Nq : ℕ, 0 < ε ∧ 0 ≤ Kq ∧ 0 ≤ Bq ∧
      ∀ (a₀ : DressedSourceParameter F₀.s₀.1 F₀.bStar)
        {β δ : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F₀.physicalSetup a₀ →
      ∀ (Δuv Δvac : ℂ) (Buv Bvac : ℝ),
      0 ≤ δ → δ ≤ 1 → E * δ ^ 2 ≤ ε →
      (∀ j, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ E * δ ^ 2) →
      let Δ := Δuv + M.causalQuadraticBulkDensity + Δvac
      ‖Δuv‖ ≤ Buv * δ → ‖Δvac‖ ≤ Bvac * δ →
      ‖Δ‖ ≤ (Buv + Bq * E + Bvac) * δ ∧
      ∀ (C : ℝ) {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
        (S : LastModeMovingCoordinates T y)
        (F : Finset FirstSourceEdge)
        (cut : TorusFirstStepCutoff) (c : ℝ) (_hc : c ≠ 0) {n : ℕ}
        (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → Nq ≤ T.scale →
      lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) →
      (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ≤ hi →
      cut.cutoff.weights = w →
      (∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
        firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) →
      let P₀ := sourceFastSetup S.family S.member
      let V₀ := witnessSpatialInteraction D β ξ hT cut y c out
      let Cuv := witnessMovingPhysicalSiteCovariance T S.family S.member y
      let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional Cuv) V₀
      (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
        (firstSourceOrdinaryLogCoefficient moment j)‖)) →
      P₀ = M.physical →
      M.infrared.shell.chi = M.physical.chi →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν ∧
        ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν)) ∧
        ‖S.q ν‖ < Real.pi ∧
        S.q ν = physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) →
      (∀ ν, witnessMovingModeCutoff T y P₀ (S.order (Fin.natAdd S.discarded ν)).val = 1) →
      S.mode 0 ≠ S.mode 1 →
      S.scale = (∏ j ∈ Finset.range S.J, M.torusHistory.fieldScale j) *
        (Real.sqrt (T.scale : ℝ) : ℂ) →
      (∀ ν, ‖lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)‖ ≤ C) →
      C⁻¹ ≤ 2 * lo → 2 * hi ≤ C →
      (∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
        k = rgFourierProjection M.bulk.pMinus) →
      ∃ ω : Fin S.discarded → Fin 2,
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) ∧
      let J := S.J
      (∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
      let Γ := torusFirstStepModePeriodLattice T
      let P := M.infrared
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let W := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
      let C₀ := grassmannScalarPart n W
      let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
      let a (i : Fin d) := witnessMovingCompensatingJet P₀
        (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
      let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
          bilinearForm d (Matrix.diagonal a))
      let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let G := lastModeCausalGridMoment P Γ (torusFirstStepOrientationCharacter y)⁻¹
        grid Z z (fun j => Real.sqrt (Z j / Z (j + 1))) J (Finset.univ.image e) select
        (Real.sqrt (T.scale : ℝ)) X
      let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z J)
      ∀ (Y : Algebra 2) (Vvac : ℂ) (Cuv Cvac Cterm Ccoeff : ℝ),
        ‖C₀ - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
        ‖Vvac - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ →
        ‖Complex.log (grassmannScalarPart 2 Y)‖ ≤ Cterm * δ →
        Cuv + Kq * E + Cvac + Cterm ≤ C → Ccoeff ≤ C →
        (∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ Ccoeff * δ ∧
          G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
            Complex.exp (Vvac + Complex.log (grassmannScalarPart 2 Y)) •
              NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 + (bare 1 + uMinus) • pair 1 1 +
                v • (pair 0 0 * pair 1 1))) →
        LastModeSourceFormulaSteps D β ξ T hT w y M S C Δ F := by
  obtain ⟨εQuad, Kq, Nq, hεQuad, hKq, hQuad⟩ :=
    lastMode_causalDiscardedQuadraticLog_bulkError_le_of_matchedFamily F₀
      (Scap := hi) hH hlo (show 0 ≤ H ^ 2 / 2 by positivity)
  obtain ⟨εBulk, Bq, hεBulk, hBq, hBulk⟩ :=
    lastMode_causalQuadraticBulkDensity_le_of_matchedFamily F₀
  obtain ⟨εAct, hεAct, hDen⟩ := lastMode_uniformPrefixDenominatorsNonzero_of_smallRatios F₀
  refine ⟨min εQuad (min εBulk εAct), Kq, Bq, Nq, lt_min hεQuad (lt_min hεBulk hεAct), hKq, hBq, ?_⟩
  intro a₀ β δ ξ w Dk M hM Δuv Δvac Buv Bvac hδ hδ₁ hSmall hRatio Δ hUVbulk hVacBulk
  have hδSq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hz (j : ℕ) : ‖M.torusHistory.z (j + 1)‖ ≤ E * δ ^ 2 := by
    simpa only [LastModeMatchedDispersion.torusHistory, ← Complex.ofReal_div,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hRatio j
  have hDensity := hBulk a₀ M hM (E * δ ^ 2) (by positivity)
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
  refine ⟨?_, ?_⟩
  · calc
      ‖Δ‖ ≤ (Buv * δ + Bq * (E * δ ^ 2)) + Bvac * δ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hUVbulk hDensity)) hVacBulk)
      _ ≤ (Buv * δ + Bq * (E * δ)) + Bvac * δ := by gcongr
      _ = (Buv + Bq * E + Bvac) * δ := by ring
  intro C T hT y S F cut c hc n out hShape hSize hN hsLow hsHigh hw hExternal P₀ V₀ Cuv₀ moment
    hSum hP hχ hNear hGeo hUVplateau hDistinct hScale hBare hLower hUpper hZero
  have hSq : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J := by
    rw [hScale, M.causalSelectedFieldScale_sq]
  obtain ⟨ω, hActive, _⟩ := lastMode_movingDiscardedMoment_eq_outerShell_of_profile
    (hT := hT) (ξ := ξ) (M := M) S F hP hχ
  have hq ν := (hGeo ν).2.2.2
  refine ⟨ω, hActive, ?_⟩
  intro J hPlateau d grid Γ P e Z z W C₀ φ a X select G bare Y Vvac Cuv Cvac Cterm Ccoeff
    hUV hVac hTerm hConst hCoeff hTerminal
  have hNearPlus := hNear 0
  have hNearMinus := hNear 1
  rw [M.center_eq.1] at hNearPlus
  rw [M.center_eq.2] at hNearMinus
  let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
    Dk (S.mode 0) (S.mode 1)
  have hDeleted : det ≠ 0 := lastMode_deletedDeterminant_ne_zero_of_nearest hZero hNearPlus hNearMinus
  have hNonzero := hDen a₀ M hM J (fun j _ => (hRatio j).trans
    (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))))
  let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let L ν := linearDispersion P.shell ν
  let R ν x := localDispersion P.shell ν x - L ν x
  let logGrid := ∑ j ∈ Finset.range J, ∑ i, Complex.log (1 + (z j : ℂ) *
    (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P (j + 1) (q i) : ℂ) else 0) *
    L (grid i).1 (q i) / (L (grid i).1 (q i) + R (grid i).1 (q i) / (Z j : ℂ)))
  let x i := physicalTorusChartDifference (S.discardedMomentum i) (P.shell.p (ω i))
  let logSum := ∑ j ∈ Finset.range J, ∑ i, Complex.log (1 + (z j : ℂ) *
    (adaptedInfraredCutoff P (j + 1) (x i) : ℂ) * L (ω i) (x i) /
      (L (ω i) (x i) + R (ω i) (x i) / (Z j : ℂ)))
  have hLogs : logGrid = logSum :=
    Finset.sum_congr rfl fun j _ => causalGridLog_eq_discardedLog S P ω grid Z z j
  have hQuad' := hQuad a₀ M hM hχ T y S J hShape hSize hN
    (rgTorusVolume_le_of_shape T H hH hShape) hsLow hsHigh E hE
    (hSmall.trans (min_le_left _ _)) hz hNear (fun ν => (hGeo ν).1)
    (fun ν => (hGeo ν).2.1) (fun ν => (hGeo ν).2.2.1) hPlateau ω hP hActive
  let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
  let jac := (M.torusHistory.Z J / (T.scale : ℂ)) ^ 2
  let Pactual := S.polynomial D β ξ hT w F 0
  let logTerm := Complex.log (grassmannScalarPart 2 Y)
  have hExact := S.polynomial_atZero_eq_causalGridMoment_of_nonzeroDenominators
    (D := D) (ξ := ξ) (hT := hT) M F cut c hc out ω hExternal hP hχ hNear hActive hq
    hUVplateau hScale hPlateau hNonzero grid hDeleted hSum
  rw [hw] at hExact
  change Pactual = (phase * jac * det) • (Complex.exp (C₀ + logGrid) •
    (G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) at hExact
  obtain ⟨up, um, v, hTerms, hTerminal⟩ := hTerminal
  let Haction : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  let logTotal := C₀ + logGrid + (Vvac + logTerm)
  change G * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) =
    Complex.exp (Vvac + logTerm) • NormedSpace.exp Haction at hTerminal
  change Pactual = _ at hExact
  rw [hTerminal, smul_smul, smul_smul, mul_assoc, ← Complex.exp_add] at hExact
  have hExpScalar : grassmannScalarPart 2 (NormedSpace.exp Haction) = 1 :=
    grassmannScalarPart_lastModeExp _ _ _
  have hPscalar : grassmannScalarPart 2 Pactual = (phase * jac * det) * Complex.exp logTotal := by
    rw [hExact, map_smul, hExpScalar, smul_eq_mul, mul_one]
  let vol : ℂ := rgTorusVolume T
  let smooth := 2 * ∑ j ∈ Finset.range J, Complex.log (1 + M.torusHistory.z (j + 1))
  let r := (C₀ - vol * Δuv) + (logSum + smooth - vol * M.causalQuadraticBulkDensity) +
    (Vvac - vol * Δvac) + logTerm
  have hRem : ‖r‖ ≤ (Cuv + Kq * E + Cvac + Cterm) * δ := by
    have hQuad'' : ‖logSum + smooth - vol * M.causalQuadraticBulkDensity‖ ≤ Kq * E * δ :=
      hQuad'.trans (mul_le_mul_of_nonneg_left hδSq (mul_nonneg hKq hE))
    dsimp only [r]
    calc
      _ ≤ ((Cuv * δ + Kq * E * δ) + Cvac * δ) + Cterm * δ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hUV hQuad'')) hVac))
          hTerm)
      _ = _ := by ring
  have hTotal : logTotal = vol * Δ + (-smooth) + r := by
    dsimp only [logTotal, r, Δ]
    rw [hLogs]
    ring
  apply S.sourceFormulaSteps_of_physicalReadouts hT M F hLower hUpper hsLow hsHigh
    hP hχ hUVplateau hNear hDistinct (fun ν => ⟨(hGeo ν).1, (hGeo ν).2.1⟩)
    hPlateau hZero hSq Δ hBare
  · refine ⟨up, um, v, hTerms.trans (mul_le_mul_of_nonneg_right hCoeff hδ), ?_⟩
    exact hPscalar.symm ▸ hExact
  · refine ⟨phase, r, by simp only [phase, norm_inv, lastMode_fourierJacobian_norm, inv_one],
      hRem.trans (mul_le_mul_of_nonneg_right hConst hδ), ?_⟩
    change grassmannScalarPart 2 Pactual =
      phase * Complex.exp (vol * Δ) * ((T.scale : ℂ) ^ 2)⁻¹ * det * Complex.exp r
    rw [hPscalar, hTotal, Complex.exp_add, Complex.exp_add,
      show Complex.exp (-smooth) = _ from lastMode_exp_neg_deletedSmoothLogs M.torusHistory J,
      ← witnessLastMode_normalizationCancellation M.torusHistory J (T.scale : ℂ)]
    dsimp only [jac]
    ring

end TiltedIsing.Impl.Transfer
