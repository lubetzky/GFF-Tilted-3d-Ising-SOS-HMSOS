-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54PhysicalCanonicalStop
public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaPhysicalGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingFullChartReadout
public import TiltedIsing.Impl.Transfer.LastModeMatchedCausalNormalization
import TiltedIsing.Impl.Transfer.LastModeMovingSelectedKinetic
import Mathlib.Tactic

/-! # Zero-source formula at the positive physical stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Read the zero-source partition at the positive physical stop from the
ultraviolet chart and the matched history. Both the vacuum and
interaction are read from the same terminal moment selected for the
deleted determinant. The matched member supplies its own causal
readouts and bounds at the common parameters `MP`. The scalar density
is fixed before choosing the torus, twist or finite source set
(Theorem 5.29 [`thm:matched-bulk-flow`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_zeroSourceAt_of_f54UltravioletChart_and_matchedHistory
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
    (MP : CoefficientRgMatchedFlowParameters)
    (A Buv Cuv : ℝ) (hA : 0 ≤ A) (hBuv : 0 ≤ Buv) (hCuv : 0 ≤ Cuv) :
    ∃ cap ε : ℝ, 0 < cap ∧ 0 < ε ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → ∃ N₀ : ℕ,
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar) {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
    M.bulk.FlowIsCausal → M.bulk.UniformBounds MP.C MP.rDecay →
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let V := M.bulk.initialInteraction
    let gM := M.bulk.normalizedShells
    let history := M.bulk.prescribedHistory
    let g := criticalCausalShells Dh full
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    V.PhysicalReal →
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D gM
    let input j := G.flowInput D.shell history V j
    let s j := infraredScale D.shell j
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) C.cΓ r (input j)
    ∀ Δuv : ℂ, ‖Δuv‖ ≤ Buv * δ →
    let Δ := Δuv + M.causalQuadraticBulkDensity + Δvac
    ∀ (hbudget : LastModeF54ShellBudgetAt M H lo C)
      {T : RGTorusShape} {y : Fin 3 → ℂ} (S₀ : LastModeMovingCoordinates T y),
    let S := S₀.withPositiveScale M
    N₀ ≤ T.scale → sourceFastSetup S.family S.member = M.physical →
    rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) → 2 * H < (T.scale : ℝ) →
    let J := S.J + 1
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
    (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ hi →
    (∀ ν, rgFourierProjection (D.shell.p ν + S.q ν) = S.mode ν ∧
      ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (D.shell.p ν)) ∧ ‖S.q ν‖ < Real.pi ∧
      S.q ν = physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) →
    (∀ j ≤ J, ∀ ν, adaptedInfraredCutoff D j (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
    S.mode 0 ≠ S.mode 1 →
    (∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1) →
    (∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨ k = rgFourierProjection M.bulk.pMinus) →
    (∀ ν, ‖lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)‖ ≤ A) →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let κ := C.κ / 2
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (W : RenormalizedQuasiparticleInteraction)
      (η : ℝ),
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1),
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (gM j))
      D.shell history V J η δ →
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
    ∀ (hVu : V.FiniteAt κ C.ρ (s 0))
      (hβ : β ∈ A₀.betaRange) {ξ : Ξ} (hξ : ξ ∈ A₀.parameterRange)
      (hT : T ∈ A₀.tori) (hy : IsUnitTwist y) (Fsupport : Finset FirstSourceEdge)
      (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    cut.cutoff.weights = w →
    (∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) →
    let log := S.ultravioletSiteLog β ξ hT cut c out
    (∀ U, Summable (fun r => ‖(monomialBasis n).coord U (log r)‖)) →
    let L := S.ultravioletSignedSameGridChart β ξ hT cut c out D.shell.p κ C.ρ (s 0) hρ (hs 0)
    let raw := V.periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hVu
    let outer := witnessGridChartAlternating Γ τ hτ κ C.ρ (s 0) hρ (hs 0)
      (L + lastMode_compensatingChart Γ τ κ C.ρ (s 0) M.physical)
    ENNReal.ofReal ‖outer - raw‖ ≤ ENNReal.ofReal (((s 0) ^ 2)⁻¹ *
      (B₁ * Real.exp (-a₁ * Real.sqrt ((T.scale : ℝ) / H)) +
       B₂ * Real.exp (-a₂ * Real.sqrt ((T.scale : ℝ) / H)) + B₃ * Real.exp (-a₃ * (T.scale : ℝ)))) →
    ‖grassmannScalarPart n (∑' r, log r) - (rgTorusVolume T : ℂ) * Δuv‖ ≤ Cuv * δ →
    ‖Δ‖ ≤ cap * δ ∧
    LastModeSourceFormulaSteps A₀ β ξ T hT w y M S cap Δ Fsupport ∧
    LastModeZeroSourceAt M T y Δ (rgBerezin A₀ β hβ ξ hξ T hT w y hy.1 (fun _ => 0)) cap := by
  have hFlowCap : 0 < MP.C := MP.C_pos
  obtain ⟨Cvac, Cbulk, Cterm, Ccoeff, εstop, hCvac, hCbulk, hCterm, hCcoeff, hεstop, hStop⟩ :=
    lastMode_f54PhysicalGridTerminalMoment_of_ultravioletChart_and_historyBounds A₀
      F H lo hi Imax cPlanar hH hlo hhi hI hP C hGram M₀ hM₀
      B₁ B₂ B₃ a₁ a₂ a₃ sMin sMax ηuv rate hB₁ hB₂ hB₃ hsMin hsMax hηuv hrate hr₁ hr₂ hr₃
      hcalc MP.C MP.C_pos.le MP.C MP.rDecay MP.rDecay_pos.le
  obtain ⟨εq, Kq, Bq, Nq, hεq, hKq, hBq, hQuad⟩ :=
    LastModeMovingCoordinates.sourceFormulaSteps_of_physicalGridTerminalReadout
      (D := A₀) (hi := hi) F hH hlo MP.C_pos.le
  let bulkCap := Buv + Bq * MP.C + Cbulk
  let scalarCap := Cuv + Kq * MP.C + Cvac + Cterm
  let cap := 1 + (2 * lo)⁻¹ + 2 * hi + A + bulkCap + scalarCap + Ccoeff
  have hBulkCap : 0 ≤ bulkCap := by dsimp only [bulkCap]; positivity
  have hScalarCap : 0 ≤ scalarCap := by dsimp only [scalarCap]; positivity
  have hLoInv : 0 ≤ (2 * lo)⁻¹ := by positivity
  have hHi : 0 ≤ 2 * hi := by positivity
  have hcap : 0 < cap := by dsimp only [cap]; linarith
  have hcapLow : cap⁻¹ ≤ 2 * lo := by
    have h : (2 * lo)⁻¹ ≤ cap := by dsimp only [cap]; linarith
    exact (inv_le_comm₀ hcap (by positivity : 0 < 2 * lo)).2 h
  let ε := min εstop (min 1 (εq / (MP.C + 1)))
  have hε : 0 < ε := lt_min hεstop (lt_min one_pos (div_pos hεq (by positivity)))
  refine ⟨cap, ε, hcap, hε, ?_⟩
  intro δ hδ hδsmall
  have hδ₁ : δ ≤ 1 := hδsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδSq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  have hsmallQ : MP.C * δ ^ 2 ≤ εq := by
    have h := hδsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      MP.C * δ ^ 2 ≤ (MP.C + 1) * δ :=
        (mul_le_mul_of_nonneg_left hδSq MP.C_pos.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
      _ ≤ εq := by simpa only [mul_comm] using (le_div_iff₀ (by positivity)).mp h
  obtain ⟨Nuv, hStop⟩ := hStop hδ (hδsmall.trans (min_le_left _ _))
  refine ⟨max Nuv Nq, ?_⟩
  intro a β w Dk M hM hχ hCausal hBounds D Z Dh full V gM history g
    hReal G input s Δvac Δuv hUVbulk Δ
    hbudget T y S₀ S hN hPhys hShape hSize hLarge J θ hLow hHigh hGeo hPlateau hNear hDistinct
    hUVplateau hZero hBare Γ τ κ hρ hs hτ d m grid site W η χ phase hphase
    hFlow hVfin hVtrim hNorm hInv hShell hMin hMax hpW hBall hRadius hVuv
    hβ ξ hξ hT hy Fsupport cut c hc n out hWeight hExternal log hSum L
    raw outer hError hUV
  obtain ⟨hHistoryReal, hStep, hLocal, hZ, hg, hHistory, _⟩ :=
    M.causalReadouts_of_flowIsCausal hCausal
  obtain ⟨_, hHist, hLim, hRatio⟩ := hBounds
  rw [M.decay_eq] at hHist hLim hRatio
  have hStopOf (ω : Fin S.discarded → Fin 2) :=
    hStop a M hM hχ hbudget S ((le_max_left _ _).trans hN) hPhys hShape hSize
      hLow hHigh (fun ν => (hGeo ν).2.2.2) (hPlateau J le_rfl) hNear ω hRatio
      hτ grid site W η hphase hZ hg hHistory hStep hReal hHistoryReal
      hFlow hHist hLim hVfin hVtrim hNorm hInv hShell hMin hMax hpW hBall hRadius hLocal
      hVuv hβ hξ hT cut c out hSum hError
  have hDensity : ‖Δvac‖ ≤ Cbulk * δ := (hStopOf (fun _ => 0)).1
  obtain ⟨hBulk, hQuad⟩ := hQuad a M hM Δuv Δvac Buv Cbulk hδ.le hδ₁ hsmallQ hRatio hUVbulk hDensity
  have hScale : S.scale = (∏ j ∈ Finset.range S.J, M.torusHistory.fieldScale j) *
      (Real.sqrt (T.scale : ℝ) : ℂ) :=
    (M.causalSelectedFieldScale_eq_positiveRoot T.scale S.J).symm
  have hBareCap (ν : Fin 2) :
      ‖lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)‖ ≤ cap :=
    (hBare ν).trans (by dsimp only [cap]; linarith)
  obtain ⟨ω, _, hSteps⟩ :=
    hQuad cap hT S Fsupport cut c hc out hShape hLarge ((le_max_right _ _).trans hN)
      hLow hHigh hWeight hExternal hSum hPhys hχ hNear hGeo hUVplateau hDistinct hScale
      hBareCap hcapLow (by dsimp only [cap]; linarith) hZero
  obtain ⟨_, vacuum, terminal, hVac, _, hTerm, _, hAction⟩ := hStopOf ω
  have steps := hSteps hPlateau grid terminal vacuum Cuv Cvac Cterm Ccoeff hUV hVac hTerm
    (by change scalarCap ≤ cap; dsimp only [cap]; linarith)
    (by dsimp only [cap]; linarith) hAction
  refine ⟨hBulk.trans (mul_le_mul_of_nonneg_right ?_ hδ.le), steps, ?_⟩
  · change bulkCap ≤ cap
    dsimp only [cap]
    linarith
  · exact lastMode_zeroSourceAt_of_steps hβ hξ hy hcap.le hδ₁ steps

end TiltedIsing.Impl.Transfer
