-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54Initial
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
import TiltedIsing.Impl.Transfer.LastModeMovingF54ReflectedInitial
import TiltedIsing.Impl.Transfer.LastModeMovingSamplingProjection
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog

/-! # The actual physical ultraviolet exponent at the bare input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The ultraviolet chart initializes at the original character.
The representative shift preserves the signed dual of the literal active
exponential and inherits the three-rate estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.f54PhysicalInitial_of_ultravioletChart
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {δ : ℝ}
    (C : JetFlowConstants) (B₁ B₂ B₃ a₁ a₂ a₃ H sMin sMax η rate : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hH : 0 < H) (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hη : 0 < η) (hδ : 0 < δ)
    (hrate : 0 < rate) (hr₁ : rate < a₁) (hr₂ : rate < a₂)
    (hr₃ : rate / Real.sqrt H < a₃) :
    ∃ N₀ : ℕ,
    ∀ {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ)
      (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
      (S : LastModeMovingCoordinates T y) (hN : N₀ ≤ T.scale.val)
      (hP : sourceFastSetup S.family S.member = M.physical)
      (hχ : M.infrared.shell.chi = M.physical.chi)
      (cut : TorusFirstStepCutoff) (c : ℝ) {n d : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)),
    let P := M.infrared
    let s := infraredScale P.shell 0
    let V := M.bulk.initialInteraction
    let g := M.bulk.normalizedShells
    let A := M.bulk.prescribedHistory
    let κ := C.κ / 2
    let hκ := half_pos C.κ_pos
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs : 0 < s := div_pos P.shell.dStar.property (by positivity)
    sMin ≤ s → s ≤ sMax →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = P.shell.p),
    (∀ q, momentumNorm (P.A q) ≤ 2 * s → momentumNorm q ≤ W.radius) →
    W.radius ≤ jetEnlargedSamplingRadius P 0 →
    ∀ (H₀ : JetKernelPrescribedHistory), A = criticalOuterHistory H₀ →
    V.localReadout (infraredScale (criticalHalfCutoff P).shell 0) = H₀.localCoefficients 0 →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1),
    let phase (a : Fin 4) :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹
        else τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (z : Γ),
      ‖phase (a i.succ).1 z‖ = 1),
    letI := jetF54SamplingKernel P
    let G := sourceRGIntegration P g
    let bare := G.flowInput P.shell A V 0
    ∀ (J : ℕ) (ε : ℝ),
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing P (g j))
      P.shell A V J ε δ →
    ∀ (hV : V.FiniteAt κ C.ρ s),
    let raw := V.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ C.ρ s hκ.le hρ hs hV
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
    let read := finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ C.ρ s
    (∀ U, Summable (fun r => ‖(monomialBasis n).coord U (log r)‖)) →
    let L := S.ultravioletSignedSameGridChart β ξ hT cut c out P.shell.p κ C.ρ s hρ hs
    let X := witnessGridChartAlternating Γ τ hτ κ C.ρ s hρ hs
      (L + lastMode_compensatingChart Γ τ κ C.ρ s M.physical)
    ENNReal.ofReal ‖X - raw‖ ≤ ENNReal.ofReal ((s ^ 2)⁻¹ *
      (B₁ * Real.exp (-a₁ * Real.sqrt ((T.scale : ℝ) / H)) +
       B₂ * Real.exp (-a₂ * Real.sqrt ((T.scale : ℝ) / H)) + B₃ * Real.exp (-a₃ * (T.scale : ℝ)))) →
    ∃ hbare : bare.FiniteAt κ C.ρ s,
      let bulk := bare.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        hphase κ C.ρ s hκ.le hρ hs hbare
      let Y := X + (bulk - raw)
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let active := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff P 0 (q i) ≠ 0)
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      let U := ∑' r, log r
      let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
      let E := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
        (U - grassmannScalarPart n U • 1) +
        bilinearForm d (Matrix.diagonal a)
      WitnessGridChartBalanced Y ∧
        project (NormedSpace.exp E) = project (IsNilpotent.exp (read Y)) ∧
        ‖Y - bulk‖ ≤ η * δ * Real.exp
          (-(rate / Real.sqrt (H * sMax)) * Real.sqrt ((T.scale : ℝ) * s)) := by
  obtain ⟨N₀, hinit⟩ := lastMode_f54Initial_of_compensatedOuterError C
    B₁ B₂ B₃ a₁ a₂ a₃ H sMin η δ rate hB₁ hB₂ hB₃ hH hsMin hη hδ hrate hr₁ hr₂ hr₃
  refine ⟨N₀, ?_⟩
  intro β w Dk M hβ ξ hξ T hT y S hN hP hχ cut c n d out grid P s V g A κ hκ hρ hs
    hMin hMax W hp hball hrad H₀ hH₀ hlocal Γ τ hτ phase hphase G bare J ε hflow hV raw
    log φ read hlog L X herr
  have hlocal' : A.localCoefficients 0 = V.localReadout s :=
    hH₀ ▸ lastMode_outerInitialReadout_of_halfChart P V H₀ hlocal
  obtain ⟨hX, hactive, _, _⟩ :=
    S.ultravioletSignedSameGridSeed_of_summable hβ hξ M hP hχ hT cut c out grid κ C.ρ hρ hlog hτ
  obtain ⟨hb, hY, hproject, hnorm⟩ := hinit M hMin W hp hball hrad hlocal' Γ τ hτ grid
    J ε hflow hV T.scale.val hN X hX herr
  refine ⟨hb, ?_⟩
  intro bulk Y q active project U a E
  have hy : project (read Y) = project (read X) :=
    lastMode_cutoffReadout_eq_of_adaptedBallReadout P 0 q _ _ hproject
  have hnilX : IsNilpotent (read X) :=
    (witnessGridChartPolynomial_even_nilpotent Γ P.shell.p τ grid κ C.ρ s hρ hs _ hX).2
  have hnilY : IsNilpotent (read Y) :=
    (witnessGridChartPolynomial_even_nilpotent Γ P.shell.p τ grid κ C.ρ s hρ hs _ hY).2
  have hexp (F : Algebra d) : project (NormedSpace.exp F) = NormedSpace.exp (project F) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) project
      project.toLinearMap.continuous_of_finiteDimensional F
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top F 0)
  refine ⟨hY, ?_, hnorm.trans ?_⟩
  · change project (NormedSpace.exp E) = project (IsNilpotent.exp (read X)) at hactive
    rw [hactive, ← lastMode_exp_eq_nilpotent _ hnilX, ← lastMode_exp_eq_nilpotent _ hnilY, hexp, hexp, hy]
  · have hN : 0 ≤ (T.scale : ℝ) := Nat.cast_nonneg _
    have hroot : Real.sqrt ((T.scale : ℝ) * s) ≤
        Real.sqrt (H * sMax) * Real.sqrt ((T.scale : ℝ) / H) := by
      rw [← Real.sqrt_mul (mul_nonneg hH.le hsMax.le)]
      apply Real.sqrt_le_sqrt
      calc
        (T.scale : ℝ) * s ≤ (T.scale : ℝ) * sMax := mul_le_mul_of_nonneg_left hMax hN
        _ = H * sMax * ((T.scale : ℝ) / H) := by field_simp
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hη.le hδ.le)
    apply Real.exp_le_exp.mpr
    have hden := Real.sqrt_pos.mpr (mul_pos hH hsMax)
    have hrate' : 0 ≤ rate / Real.sqrt (H * sMax) := (div_pos hrate hden).le
    have h := mul_le_mul_of_nonneg_left hroot hrate'
    rw [← mul_assoc, div_mul_cancel₀ _ hden.ne'] at h
    linarith only [h]

end TiltedIsing.Impl.Transfer
