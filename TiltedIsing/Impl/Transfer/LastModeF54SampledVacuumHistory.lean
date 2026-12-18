-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPrefixCharts
public import TiltedIsing.Impl.Transfer.LastModeF54SampledStoppedVacuum
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalPrefix
import TiltedIsing.Impl.Transfer.LastModeMovingSamplingProjection
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Vacuum comparison with the bounded matched flow as the planar input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The stopped vacuum uses the same corrected charts as the physical
winding history. A single stronger norm of the canonical input supplies the
two degree weights required by the vacuum estimate. The winding estimates compare both incoming and untrimmed outgoing
charts on this same history.
The exact retained partition carries the ultraviolet scalar and these
same shell vacuum terms (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledF54Vacuum_of_compensatedHistory
    (H lo hi Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 1 ≤ Imax) (hP : 0 < cPlanar)
    (C : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (huv M₀ Mkin B : ℝ) (hUV : 0 < huv) (hM₀ : 0 ≤ M₀) (hkin : 0 ≤ Mkin) (hB : 0 ≤ B)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K Cvac Cbulk ε rate amplitude mass E : ℝ,
      0 < K ∧ 0 < Cvac ∧ 0 ≤ Cbulk ∧ 0 < ε ∧ 0 < rate ∧ 0 ≤ amplitude ∧ 0 ≤ mass ∧ 0 ≤ E ∧
    ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory) (δ : ℝ),
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    let t j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    (∀ j, 0 < R.Z j) →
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
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (Jstop : ℕ),
    let J := Jstop + 1
    lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let cGram := C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) {d m : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (W : RenormalizedQuasiparticleInteraction) (U₀ : FiniteVolumeJetChart Γ)
      (η : ℝ),
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
            ((R.z (j + 1) : ℂ) / ζ j))
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1),
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let input j := G.flowInput D.shell history V j
    let output j := G.flowOutput D.shell history V j
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
      D.shell history V J η δ →
    0 ≤ δ → δ ≤ ε →
    (∀ j, (input j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤ ENNReal.ofReal (M₀ * δ)) →
    ‖A J‖ ≤ Mkin * δ →
    ∀ (hbare : (input 0).FiniteAt κ C.ρ (s 0)),
    ‖U₀ - (input 0).periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hbare‖ ≤ B * δ * Real.exp (-huv * Real.sqrt (T.scale * s 0)) →
    WitnessGridChartBalanced U₀ →
    ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    ∃ sampled rawBulk : ℕ → FiniteVolumeJetChart Γ,
      let shift j := sampled (j + 1) - rawBulk j
      let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
      let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
      let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
        t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
      let vac j r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
      let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) cGram r (input j)
      (∀ j ≤ J, ∃ hf : (input j).FiniteAt κ C.ρ (s j),
        sampled j + A j = (input j).periodizedChart Γ phase hphase κ C.ρ (s j)
          (half_pos C.κ_pos).le hρ (hs j) hf) ∧
      (∀ j < J, ∃ hf : (output j).FiniteAt κ C.ρ (s (j + 1)),
        rawBulk j = (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1))
          (half_pos C.κ_pos).le hρ (hs (j + 1)) hf) ∧
      (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧
      (∀ j ≤ J, ‖U j - sampled j‖ ≤
        E * δ * Real.exp (-(rate / 2) * Real.sqrt ((T.scale : ℝ) * s j))) ∧
      (∀ j < J,
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
          (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
            (hs j) (ζ j) (U j + A j) r) - rawBulk j‖ ≤
          E * δ * Real.exp (-(rate / 2) * Real.sqrt ((T.scale : ℝ) * s (j + 1)))) ∧
      (∀ j < J,
        let active := finiteVolumeAdaptedActiveModes D (j + 1)
          (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
          (read (j + 1) (shift j)) = 0) ∧
      (∀ j < J, WitnessGridChartBalanced (shift j) ∧
        let active := Finset.univ.filter (fun i =>
          adaptedInfraredCutoff D (j + 1) (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
          (read (j + 1) (shift j)) = 0) ∧
      (∀ j < J, ‖sampled j + A j‖ ≤ mass * δ) ∧ ‖sampled J‖ ≤ mass * δ ∧
      ‖U₀ - sampled 0‖ ≤ amplitude * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s 0)) ∧
      (∀ j < J,
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
          (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
            (hs j) (ζ j) (sampled j + A j) r) - rawBulk j‖ ≤
          amplitude * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s (j + 1)))) ∧
      ‖U J‖ ≤ K * δ ∧
      (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
        (let order := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
          hρ (hs j) (ζ j) (U j + A j)
         Summable (fun r => ‖order r‖)) ∧ Summable (fun r => ‖vac j r‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧
      ‖(∑ j ∈ Finset.range J, ∑' r, vac j r) - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ ∧
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let cut j i := adaptedInfraredCutoff D j (q i)
      let active j := Finset.univ.filter (fun i : Fin d => cut j i ≠ 0)
      let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
      let kinetic : ℕ → Algebra d
        | 0 => 0
        | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
            if cut (j + 1) i = 0 then 0
            else -((R.z (j + 1) : ℂ) / ζ j) * linearDispersion D.shell (grid i).1 (q i))
      ∀ (initialLog : Algebra d) (uvLog : ℂ),
      project 0 (NormedSpace.exp initialLog) = project 0 (IsNilpotent.exp (read 0 U₀)) →
      let finite := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic
        (NormedSpace.exp (uvLog • 1 + initialLog))
      ∀ j ≤ J,
        project j (finite j) =
          Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vac k r) •
            project j (IsNilpotent.exp (read j (U j))) ∧
        grassmannScalarPart d (finite j) =
          Complex.exp (uvLog + ∑ k ∈ Finset.range j, ∑' r, vac k r) := by
  obtain ⟨Kwind, rate, hKwind, hrate, hcharts⟩ :=
    lastMode_sampledPrefixCharts_of_forwardStep H lo Imax hH hlo hI C hcalc
  let c := min huv rate
  have hc : 0 < c := lt_min hUV hrate
  let Mbound := M₀ + Mkin
  let Bbound := max B (Kwind * M₀)
  have hMbound : 0 ≤ Mbound := add_nonneg hM₀ hkin
  have hBbound : 0 ≤ Bbound := hB.trans (le_max_left _ _)
  obtain ⟨K, Cvac, Cbulk, ε, reserve, E, hK, hCvac, hCbulk, hε, hreserve, hreserveLe, hE, hVac⟩ :=
    lastMode_sampledF54StoppedVacuum_of_incomingChartComparison H lo hi Imax cPlanar hH hlo hhi hI hP
      C hGram c (c / 2) Mbound Bbound (half_pos hc) (half_lt_self hc) hMbound hBbound
  let εsmall := (1 + (C.c₁ / C.cΓ) * M₀)⁻¹
  have hΛ : 0 < C.c₁ / C.cΓ := div_pos C.c₁_pos C.cΓ_pos
  have hεsmall : 0 < εsmall := inv_pos.mpr (by positivity)
  refine ⟨K, Cvac, Cbulk, min ε εsmall, c, Bbound, Mbound, E,
    hK, hCvac, hCbulk, lt_min hε hεsmall, hc, hBbound, hMbound, hE, ?_⟩
  intro D V Hflow δ Dh R ζ P g history t hZ hbudget hstep hV hHflow T hshape hsize θ hθ Jstop J
    hloStop hhiStop Γ τ s κ cGram hρ hs hτ d m grid site W U₀ η A χ phase hphase G input output
    hflow hδ hsmall hnorm hterminal hbare hinit hU₀ hInv hShell

  letI := jetF54SamplingKernel D
  have hR : 0 ≤ M₀ * δ := mul_nonneg hM₀ hδ
  have hRsmall : (C.c₁ / C.cΓ) * (M₀ * δ) ≤ 1 := by
    have he : δ ≤ 1 / (1 + (C.c₁ / C.cΓ) * M₀) := by
      simpa only [εsmall, one_div] using hsmall.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0 < 1 + (C.c₁ / C.cΓ) * M₀ by positivity)).mp he
    rw [← mul_assoc]
    nlinarith only [hδ, hh]
  have hρreserve : C.ρ ≤ (5 / 4 : ℝ) * C.ρ := by linarith only [hρ]
  have hweight (k ρ : ℝ) (hk : k ≤ C.κ) (hρ₀ : 0 ≤ ρ)
      (hρ₁ : ρ ≤ (5 / 4 : ℝ) * C.ρ) (j : ℕ) :
      (input j).normAt k ρ (s j) ≤ ENNReal.ofReal (M₀ * δ) := by
    refine ((input j).normAt_le_of_spatialWeight_le (hs j).le hk).trans ?_
    refine (le_trans ?_ (hnorm j))
    unfold JetKernel.normAt
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_right ?_ bot_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₀ hρ₁ _) (Real.rpow_nonneg (hs j).le _)
  obtain ⟨fin, sampled, rawBulk, hchart, hout⟩ :=
    hcharts D V Hflow δ hInv hbudget hstep hV hHflow T hshape hsize θ hθ J hloStop
      hτ hphase grid W η (M₀ * δ) hR hflow (fun j _ => hweight C.κ C.ρ le_rfl hρ.le hρreserve j)
      hRsmall
  have he (u r : ℝ) (hu : c ≤ u) (hr : 0 ≤ r) :
      Real.exp (-u * r) ≤ Real.exp (-c * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) hr)
  have hchartMass (j : ℕ) (hj : j ≤ J) : ‖sampled j + A j‖ ≤ M₀ * δ := by
    have h := hchart j hj
    change sampled j + A j = _ at h
    rw [h]
    have hb := ((input j).periodizedChart_norm_le Γ phase hphase κ C.ρ (s j)
      (half_pos C.κ_pos).le hρ (hs j) (fin j hj)).2
    have hbound := ENNReal.toReal_le_of_le_ofReal hR (hb.trans
      (hweight κ C.ρ (half_le_self C.κ_pos.le) hρ.le hρreserve j))
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hbound
  have hMass : ‖sampled J‖ ≤ Mbound * δ := by
    rw [← add_sub_cancel_right (sampled J) (A J)]
    exact (norm_sub_le _ _).trans ((add_le_add (hchartMass J le_rfl) hterminal).trans_eq (add_mul _ _ _).symm)
  have hUVchart : ‖U₀ - sampled 0‖ ≤ Bbound * δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s 0)) := by
    have hchart₀ := hchart 0 (Nat.zero_le J)
    change sampled 0 + 0 = _ at hchart₀
    rw [add_zero] at hchart₀
    rw [hchart₀]
    exact hinit.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
      (he huv _ (min_le_left _ _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      (mul_nonneg hBbound hδ))
  have hw (j : ℕ) (hj : j < J) :
      ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
        (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
          (hs j) (ζ j) (sampled j + A j) r) - rawBulk j‖ ≤
        Bbound * δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s (j + 1))) := by
    have h := (hout j hj).2.1
    change ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
      (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
        (hs j) (history.normalization j) (sampled j + A j) r) - rawBulk j‖ ≤ _ at h
    have hscale : s (j + 1) = s j / 2 := infraredScale_succ D.shell j
    have halt (u : ℝ) (hu : u = s j / 2) (hpos : 0 < u) :
        witnessGridChartAlternating Γ τ hτ κ C.ρ u hρ hpos =
          witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j)) := by
      subst u
      rfl
    rw [halt _ hscale (hs (j + 1)), ← mul_assoc] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
      (he rate _ (min_le_right _ _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      (mul_nonneg hBbound hδ))
  have hκreserve : κ + reserve ≤ C.κ := by
    change C.κ / 2 + reserve ≤ _
    linarith only [hreserveLe]
  have hShell' (j : ℕ) : SourceRGShellBounds D j (κ + reserve) C.c₁ cPlanar (g j) :=
    lastMode_sourceShellBounds_weakenWeight (add_nonneg (half_pos C.κ_pos).le hreserve.le)
      hκreserve (hShell j)
  have hnormal (j : ℕ) := hweight (κ + reserve) C.ρ hκreserve hρ.le hρreserve j
  have hfine (j : ℕ) := hweight (κ + reserve) ((5 / 4 : ℝ) * C.ρ) hκreserve (by positivity) le_rfl j
  have hMδ : M₀ * δ ≤ Mbound * δ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hkin) hδ
  have hz (j : ℕ) : ζ j ≠ 0 := by
    rw [show ζ j = _ from lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (hZ (j + 1)).ne')
      (Complex.ofReal_ne_zero.mpr (hZ j).ne')
  have hAbal (j : ℕ) (_ : j < J) : WitnessGridChartBalanced (A j) := by
    cases j with
    | zero => simp [A, WitnessGridChartBalanced]
    | succ j =>
      exact witnessGridChart_alternating_balanced Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1)) _
        (lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ C.ρ hρ (j + 1)
          ((R.z (j + 1) : ℂ) / ζ j)).1
  obtain ⟨hU, hbal, hwind, hsummable, hbulk, herr⟩ := hVac D g ζ t δ hz hbudget T hshape hsize θ hθ Jstop hloStop hhiStop
    hτ grid site U₀ A sampled rawBulk rfl hAbal hU₀ (fun j hj => (hout j hj).2.2.1) hδ
    (hsmall.trans (min_le_left _ _)) hMass hUVchart hw hInv hShell' hphase input
    (fun j hj => fin j hj.le) (fun j => (hnormal j).trans_lt ENNReal.ofReal_lt_top)
    (fun j _ => (hfine j).trans_lt ENNReal.ofReal_lt_top)
    (fun j => (ENNReal.toReal_le_of_le_ofReal hR (hnormal j)).trans hMδ)
    (fun j _ => (ENNReal.toReal_le_of_le_ofReal hR (hfine j)).trans hMδ)
    (fun j hj => hchart j hj.le)
  have hShiftCutoff (j : ℕ) (hj : j < J) :
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let active := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff D (j + 1) (q i) ≠ 0)
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s (j + 1))
          (sampled (j + 1) - rawBulk j)) = 0 := by
    intro q active
    let X := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s (j + 1))
      (sampled (j + 1) - rawBulk j)
    have he : ExteriorAlgebra.map (finiteVolumeActiveModeProjection
        (finiteVolumeAdaptedActiveModes D (j + 1) q)) X =
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection
          (finiteVolumeAdaptedActiveModes D (j + 1) q)) 0 :=
      ((hout j hj).2.2.2).trans (map_zero _).symm
    exact (lastMode_cutoffReadout_eq_of_adaptedBallReadout D (j + 1) q X 0 he).trans (map_zero _)
  let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A
    (fun j => sampled (j + 1) - rawBulk j) U₀
  have hOutgoing (j : ℕ) (hj : j < J) :
      ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
        (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
          (hs j) (ζ j) (U j + A j) r) - rawBulk j‖ ≤
        E * δ * Real.exp (-(c / 2) * Real.sqrt ((T.scale : ℝ) * s (j + 1))) := by
    let out := witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
      (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram hρ
        (hs j) (ζ j) (U j + A j) r)
    have heq : U (j + 1) - sampled (j + 1) = out - rawBulk j := by
      change out + (sampled (j + 1) - rawBulk j) - sampled (j + 1) = _
      abel
    change ‖out - rawBulk j‖ ≤ _
    rw [← heq]
    exact hwind (j + 1) hj
  refine ⟨sampled, rawBulk, (fun j hj => ⟨fin j hj, hchart j hj⟩),
    (fun j hj => (hout j hj).1), hbal, hwind, hOutgoing, (fun j hj => (hout j hj).2.2.2),
    (fun j hj => ⟨(hout j hj).2.2.1, hShiftCutoff j hj⟩),
    (fun j hj => (hchartMass j hj.le).trans hMδ), hMass, hUVchart, hw, hU, hsummable, hbulk, herr, ?_⟩
  intro q cut active project kinetic initialLog uvLog hSeed finite
  exact lastMode_sampledPhysicalPrefix_of_summable D Hflow Γ θ hθ grid site κ C.ρ C.cΓ hρ C.cΓ_pos
    U₀ hU₀ (fun j => sampled (j + 1) - rawBulk j) J (fun j hj => (hout j hj).2.2.1)
    initialLog uvLog hZ hτ (fun j hj => (hsummable j hj).2.1)
    (fun j hj => (hsummable j hj).2.2) hShiftCutoff hSeed

end TiltedIsing.Impl.Transfer
