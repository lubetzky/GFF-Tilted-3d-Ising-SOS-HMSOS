-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54Initial
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveBareReadout
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletMatchedInput
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import TiltedIsing.Impl.RG.JetKernelLocalization
import Mathlib.Tactic

/-! # The reflected ultraviolet chart in the matched bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge Filter
open scoped Classical ComplexConjugate ENNReal FirstSourceGaussianBanach

/-- The initial matching in the causal half chart gives the same local jet
in the outer chart used by the ultraviolet comparison. Only the
dimensionless constant quadratic coefficient changes (§5.4.1 [`sec:infrared-scales`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_outerInitialReadout_of_halfChart
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : JetKernelPrescribedHistory)
    (h : V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
      H.localCoefficients 0) :
    (criticalOuterHistory H).localCoefficients 0 =
      V.localReadout (infraredScale D.shell 0) := by
  let s := infraredScale D.shell 0
  rw [criticalHalfCutoff_scale, infraredScale_succ] at h
  change { H.localCoefficients 0 with nu := fun v => (H.localCoefficients 0).nu v / 2 } =
    V.localReadout s
  rw [← h]
  have hunit (v : ℂ) : v / ((s / 2 : ℝ) : ℂ) / 2 = v / (s : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_pos D.shell.dStar.property (by positivity)).ne'
    field_simp
  dsimp only [s] at hunit
  simp only [JetKernel.localReadout, hunit, s]

set_option backward.isDefEq.respectTransparency false in
/-- Initialize the matched bare shell with the compensated ultraviolet chart
that carries the reflected finite-size comparison. Its active moment is the
signed dual of the physical ultraviolet moment. The first-integration bound
gives convergence at the representative radius, and the error amplitudes and
rates are shared by the compensated chart and the initialization
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54ReflectedInitial_of_uvComparison
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds A) (F : DressedDispersionSourceFastFamily)
    (cut : TorusFirstStepCutoff) (a c : ℝ) (hc : c ≠ 0)
    (hfirst : WitnessMovingFirstIntegrationBound A marked F cut a c)
    (C : JetFlowConstants) (B₁ B₂ B₃ a₁ a₂ a₃ H sMin η rate : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hH : 0 < H) (hsMin : 0 < sMin) (hη : 0 < η)
    (hrate : 0 < rate) (hr₁ : rate < a₁) (hr₂ : rate < a₂)
    (hr₃ : rate / Real.sqrt H < a₃) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∀ δ > 0, ∃ N₀ : ℕ,
    ∀ {ξ : Ξ} (hξ : ξ ∈ A.parameterRange) {T : RGTorusShape} (hT : T ∈ A.tori)
      (hN : N₀ ≤ T.scale.val) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
      (S : LastModeMovingCoordinates T y) (hF : S.family = F)
      (S' : LastModeMovingCoordinates T (fun i => conj (y i))),
    ∀ {Dk : FourierTorus → ℂ} (M : LastModeMatchedDispersion β cut.cutoff.weights Dk δ),
      sourceFastSetup S.family S.member = M.physical →
      sourceFastSetup S'.family S'.member = M.physical →
      M.infrared.shell.chi = M.physical.chi →
    let D := M.infrared
    let s := infraredScale D.shell 0
    let κ := C.κ / 2
    let hκ := half_pos C.κ_pos
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    sMin ≤ s →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p),
      (∀ q, momentumNorm (D.A q) ≤ 2 * s → momentumNorm q ≤ W.radius) →
      W.radius ≤ jetEnlargedSamplingRadius D 0 →
    let V := M.bulk.initialInteraction
    let g := M.bulk.normalizedShells
    let P := M.bulk.prescribedHistory
    ∀ (halfHistory : JetKernelPrescribedHistory),
      P = criticalOuterHistory halfHistory →
      V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
        halfHistory.localCoefficients 0 →
    letI := jetF54SamplingKernel D
    ∀ (J : ℕ) (ε r : ℝ),
      JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell P V J ε δ →
    ∀ (hV : V.FiniteAt κ C.ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    ∀ {d n m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (grid : Fin n ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ↪ Fin n),
    let p := D.shell.p
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let τ' := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
    (∀ i, 0 < adaptedInfraredCutoff D 0 (finiteVolumeBBFGridMomentum Γ τ (grid (e i)))) →
    ∀ hτ' : ∀ v z, ‖τ' v z‖ = 1,
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      ((if (a i.succ).1.val % 2 = 0 then (τ' (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ' (infraredLabelFlavor (a i.succ).1))).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n a i z, ‖phase n a i z‖ = 1),
    let b j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let U := ∑' j, log j
    let coeff (I : Finset (Fin (2 * d))) :=
      (∏ j ∈ I, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ I.card * (monomialBasis d).coord I U)
    let rows := lastModeUltravioletRelativeRows Γ τ'
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x coeff))
    let chart := finiteVolumeJetChartEncode Γ κ C.ρ s hρ hs rows
      (lastMode_ultravioletRelativeRows_finite Γ τ' κ C.ρ s b x coeff)
    let X := witnessGridChartAlternating Γ τ' hτ' κ C.ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ' κ C.ρ s M.physical)
    let raw := V.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hV
    ENNReal.ofReal ‖X - raw‖ ≤ ENNReal.ofReal ((s ^ 2)⁻¹ *
      (B₁ * Real.exp (-a₁ * Real.sqrt ((T.scale : ℝ) / H)) +
        B₂ * Real.exp (-a₂ * Real.sqrt ((T.scale : ℝ) / H)) +
        B₃ * Real.exp (-a₃ * (T.scale : ℝ)))) →
    let bare := (sourceRGIntegration D g).flowInput D.shell P V 0
    ∃ hb : bare.FiniteAt κ C.ρ s,
      let bulk := bare.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hb
      let Y := X + (bulk - raw)
      let read := finiteVolumeBBFGridChartPolynomial Γ p τ' grid' κ C.ρ s
      let active := finiteVolumeAdaptedActiveModes D 0 (fun i => finiteVolumeBBFGridMomentum Γ τ' (grid' i))
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      WitnessGridChartBalanced Y ∧ project (read Y) = project (read X) ∧
      ‖Y - bulk‖ ≤ η * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) / H)) ∧
      let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
        (r * Real.sqrt cut.cutoff.d.1) out grid p
      let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
      let g₀ := criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
      let cov := (finiteVolumeBBFGridCovariance Γ τ grid g₀).submatrix e e
      let cov' := (finiteVolumeBBFGridCovariance Γ τ' grid' g₀).submatrix e e
      let jet i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum y (grid (e i)).2⁻¹)
      finiteVolumeShellMoment cov' LinearMap.id LinearMap.id (NormedSpace.exp (restrict (read Y))) =
        ExteriorAlgebra.map (firstBulkDualGeneratorMap m)
          (finiteVolumeShellMoment (cov.map conj) LinearMap.id LinearMap.id (NormedSpace.exp
            (restrict (ExteriorAlgebra.map φ (U - grassmannScalarPart d U • 1)) +
              bilinearForm m (Matrix.diagonal fun i => conj (jet i))))) := by
  obtain ⟨_, _, _, _, hfirst⟩ := hfirst
  filter_upwards [hfirst] with β hfirst
  intro hβ δ hδ
  obtain ⟨Ninit, hinit⟩ := lastMode_f54Initial_of_compensatedOuterError C
    B₁ B₂ B₃ a₁ a₂ a₃ H sMin η δ rate hB₁ hB₂ hB₃ hH hsMin hη hδ hrate hr₁ hr₂ hr₃
  obtain ⟨Nfirst, hfirst⟩ := hfirst hβ
  refine ⟨max Ninit Nfirst, ?_⟩
  intro ξ hξ T hT hN y hy S hF S' Dk M hP hP' hχ D s κ hκ hρ hs hMin W hp hball hrad V g P
    halfHistory hHistory hHalf J ε r hflow hV Γ d n m out grid e p y' grid' τ τ' hactive hτ' phase hphase b x log U
    coeff rows chart X raw herr bare
  have hi := hfirst ξ hξ T hT ((le_max_right _ _).trans hN)
  subst F
  obtain ⟨_, hlog, htuple, _⟩ := hi S.member y hy d out
  obtain ⟨hlog, _⟩ := S.ultravioletSeries_summable_of_radius β ξ hT cut r c hc out hlog htuple
  have hchart := (S.ultravioletSignedReflection_chart_tsum hβ hξ hy.1 hy.2.1 hy.2.2 hT cut r
    out grid p κ C.ρ s hρ hs hlog).1
  have hX : WitnessGridChartBalanced X :=
    witnessGridChart_alternating_balanced Γ τ' hτ' κ C.ρ s hρ hs _
      (hchart.add (lastMode_compensatingChart_balanced Γ τ' κ C.ρ s M.physical))
  have hlocal : P.localCoefficients 0 = V.localReadout s :=
    hHistory ▸ lastMode_outerInitialReadout_of_halfChart D V halfHistory hHalf
  obtain ⟨hb, hbal, hread, hnorm⟩ := hinit M hMin W hp hball hrad hlocal Γ τ' hτ' grid'
    J ε hflow hV T.scale.val ((le_max_left _ _).trans hN) X hX herr
  have hθ : (torusFirstStepOrientationCharacter y')⁻¹ =
      ((torusFirstStepOrientationCharacter y)⁻¹)⁻¹ := by
    rw [lastMode_ultravioletOrientationCharacter_conj y hy.1 hy.2.1 hy.2.2]
  let q i := finiteVolumeBBFGridMomentum Γ τ' (grid' i)
  let active := finiteVolumeAdaptedActiveModes D 0 q
  have he (i : Fin m) : e i ∈ active := by
    have hpos : 0 < adaptedInfraredCutoff D 0 (q (e i)) := by
      change 0 < adaptedInfraredCutoff D 0
        (finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p
          (torusFirstStepOrientationCharacter y')⁻¹)
          (criticalFermiExchange (grid (e i)).1, (grid (e i)).2⁻¹))
      rw [hθ]
      exact (lastMode_ultravioletReflectedGrid_compensatingJet D M.physical Γ
        (torusFirstStepOrientationCharacter y)⁻¹ (grid (e i)).1 (grid (e i)).2 (hactive i)).1
    have hsmall : momentumNorm (D.A (s⁻¹ • q (e i))) < 2 :=
      lt_of_not_ge fun h => hpos.ne' (D.shell.chi_zero _ h)
    have hscale (u : ℝ × ℝ) : momentumNorm (s⁻¹ • u) = momentumNorm u / s := by
      unfold momentumNorm
      have h : (s⁻¹ • u).1 ^ 2 + (s⁻¹ • u).2 ^ 2 =
          (s⁻¹) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hs).le, inv_mul_eq_div]
    rw [map_smul, hscale] at hsmall
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [mul_comm (2 : ℝ)] using ((div_lt_iff₀ hs).mp hsmall).le⟩
  refine ⟨hb, hbal, hread, hnorm, ?_⟩
  let bulk := bare.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hb
  let Y := X + (bulk - raw)
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ' grid' κ C.ρ s
  let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
  have hr : restrict (read Y) = restrict (read X) := by
    have hr := congrArg restrict hread
    change restrict (ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) (read Y)) =
      restrict (ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) (read X)) at hr
    simpa only [restrict, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      gridRestriction_comp_active e active he] using hr
  have hm := S.ultravioletSignedReflection_activeBareMoment S' M hP hP' hχ hβ hξ hy.1 hy.2.1 hy.2.2
    hT cut r out grid e κ C.ρ hρ hlog hactive hτ'
  change finiteVolumeShellMoment _ LinearMap.id LinearMap.id (NormedSpace.exp (restrict (read Y))) = _
  rw [hr]
  exact hm

end TiltedIsing.Impl.Transfer
