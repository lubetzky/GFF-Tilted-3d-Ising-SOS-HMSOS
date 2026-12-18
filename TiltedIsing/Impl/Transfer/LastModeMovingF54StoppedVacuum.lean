-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledVacuumBound
public import TiltedIsing.Impl.Transfer.LastModeMovingF54SampledWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Planar density comparison for the sampled prefix at the physical stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The stopped winding bound supplies the incoming error and vacuum
summability on the same bare-and-absorbed prefix. The reference chart,
including the local subtraction, must be the periodization of the
planar incoming kernel at each scale (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54StoppedVacuum_of_incomingChartComparison
    (H lo hi Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 1 ≤ Imax) (hP : 0 < cPlanar)
    (C : JetFlowConstants)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (c c' M₀ B : ℝ) (hc' : 0 < c') (hcc' : c' < c) (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B) :
    ∃ K Cvac Cbulk ε κreserve : ℝ, 0 < K ∧ 0 < Cvac ∧ 0 ≤ Cbulk ∧ 0 < ε ∧
    0 < κreserve ∧ κreserve ≤ C.κ / 2 ∧
    ∀ {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ)
      (hbudget : LastModeF54ShellBudgetAt M H lo C)
      (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    H ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (Jstop : ℕ),
    let J := Jstop + 1
    lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
    (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ hi →
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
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
      (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (U₀ : FiniteVolumeJetChart Γ) (sampled rawBulk : ℕ → FiniteVolumeJetChart Γ),
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
            (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let order j X r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) cGram
      hρ (hs j) (ζ j) X r
    let alt j := witnessGridChartAlternating Γ τ hτ κ C.ρ (s j / 2) hρ (half_pos (hs j))
    let shift j := sampled (j + 1) - rawBulk j
    let N : ℝ := T.scale
    let U := lastModeSampledChartHistory Γ d τ hτ g κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    WitnessGridChartBalanced U₀ →
    (∀ j < J, WitnessGridChartBalanced (shift j)) →
    0 ≤ δ → δ ≤ ε →
    ‖sampled J‖ ≤ M₀ * δ →
    ‖U₀ - sampled 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt (N * s 0)) →
    (∀ j < J, ‖alt j (∑' r, order j (sampled j + A j) r) - rawBulk j‖ ≤
      B * δ * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let vac j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)
    ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    (∀ j, SourceRGShellBounds D j (κ + κreserve) C.c₁ cPlanar (g j)) →
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1) (input : ℕ → JetKernel D.shell.p)
      (hf : ∀ j < J, (input j).FiniteAt κ C.ρ (s j)),
    (∀ j, (input j).FiniteAt (κ + κreserve) C.ρ (s j)) →
    (∀ j < J, (input j).FiniteAt (κ + κreserve) ((5 / 4 : ℝ) * C.ρ) (s j)) →
    (∀ j, ((input j).normAt (κ + κreserve) C.ρ (s j)).toReal ≤ M₀ * δ) →
    (∀ j < J, ((input j).normAt (κ + κreserve) ((5 / 4 : ℝ) * C.ρ) (s j)).toReal ≤ M₀ * δ) →
    (∀ j (hj : j < J), sampled j + A j =
      (input j).periodizedChart Γ phase hphase κ C.ρ (s j) (half_pos C.κ_pos).le hρ (hs j) (hf j hj)) →
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (s j) cGram r (input j)
    ‖U J‖ ≤ K * δ ∧
    (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      Summable (fun r => ‖order j (U j + A j) r‖) ∧ Summable (fun r => ‖vac j r‖)) ∧
    ‖Δvac‖ ≤ Cbulk * δ ∧
    ‖(∑ j ∈ Finset.range J, ∑' r, vac j r) - (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ := by
  obtain ⟨K, E, εw, hK, hE, hεw, hwind⟩ := lastMode_sampledCausalWinding_of_shellComparison
    H lo C lo c c' M₀ B hlo hc' hcc' hM₀ hB
  obtain ⟨_, cre, Gram, _, hcre, hcre_le, _, hGram', hVac⟩ :=
    lastMode_sampledBareAbsorbedVacuum_of_incomingBounds (C.κ / 2) H lo Imax C.c₁ cPlanar M₀ E
      C.c₁_pos hP hM₀ hE (half_pos C.κ_pos) hH hlo hI (C.κ / 2) (half_pos C.κ_pos)
  simp only [Nat.zero_add, hGram', ← hGram] at hVac
  obtain ⟨Cvac, Cbulk, hCvac, hCbulk, hVac⟩ := hVac hi c' hhi hc'
  let Λ := C.c₁ / C.cΓ
  let A₀ := Λ * (M₀ + E)
  have hΛ : 0 ≤ Λ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hA₀ : 0 ≤ A₀ := mul_nonneg hΛ (add_nonneg hM₀ hE)
  refine ⟨K, Cvac, Cbulk, min εw (1 + A₀)⁻¹, cre, hK, hCvac, hCbulk,
    lt_min hεw (inv_pos.mpr (by positivity)), hcre, hcre_le, ?_⟩
  intro β δ w Dk M hbudget T hshape hsize θ hθ Jstop J hloStop hhiStop
    Γ D Z g t τ s ζ κ cGram hρ hs hτ d m grid site U₀ sampled rawBulk
    A order alt shift N U hU₀ hshift hδ hδsmall hmassJ hinit herror read cov f vac
    hI' hshell χ phase hphase input hf hfin hfin' hnorm hnorm' hchart Δvac
  have hscale (j : ℕ) (hj : j ≤ J) : lo ≤ N * s j := by
    apply hloStop.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold s infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  have hs₁ (j : ℕ) (_hj : j < J) : s j ≤ 1 := by
    have h := infraredScale_le_dStar D.shell j
    linarith only [h, D.shell.chart_radius, Real.pi_lt_four]
  have hmass (j : ℕ) (hj : j < J) : ‖sampled j + A j‖ ≤ M₀ * δ := by
    rw [hchart j hj]
    have hchartNorm := ((input j).periodizedChart_norm_le Γ phase hphase κ C.ρ (s j)
      (half_pos C.κ_pos).le hρ (hs j) (hf j hj)).2
    have hmono := (input j).normAt_le_of_spatialWeight_le (ρ := C.ρ) (hs j).le
      (show κ ≤ κ + cre from le_add_of_nonneg_right hcre.le)
    have h := ENNReal.toReal_mono (hfin j).ne (hchartNorm.trans hmono)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
    exact h.trans (hnorm j)
  obtain ⟨hU, _, hwindErr, hseries, _⟩ := hwind M hbudget T hshape θ hθ J hloStop hτ grid site
    U₀ sampled rawBulk hU₀ hshift hδ (hδsmall.trans (min_le_left _ _)) hscale hmass hmassJ hinit herror
  let R := (M₀ + E) * δ
  have hsmall : Λ * R ≤ 1 := by
    have hδ' : δ ≤ 1 / (1 + A₀) := by
      rw [one_div]
      exact hδsmall.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ (show 0 < 1 + A₀ by positivity)).mp hδ'
    change Λ * ((M₀ + E) * δ) ≤ 1
    rw [← mul_assoc]
    change A₀ * δ ≤ 1
    nlinarith only [hprod, hδ]
  have hM : Λ * (M₀ * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hE) hδ) hΛ).trans hsmall
  have hmargin (j : ℕ) (_hj : j < J) :
      ((input j).normAt (κ + cre) C.ρ (s j)).toReal + E * δ * Real.exp (-c' * Real.sqrt (N * s j)) ≤ R := by
    have he : Real.exp (-c' * Real.sqrt (N * s j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
    calc
      _ ≤ M₀ * δ + E * δ * 1 := add_le_add (hnorm j)
        (mul_le_mul_of_nonneg_left he (mul_nonneg hE hδ))
      _ = R := by dsimp only [R]; ring
  have hreserve : 4 * ((5 / 4 : ℝ) * Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have hh := (hbudget.2.1 0).2.2
    have ha : 0 ≤ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ 0‖)) := by positivity
    rw [mul_div_assoc]
    change (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ 0‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt C.cΓ / C.ρ)) ≤ 1 at hh
    linarith only [hh, ha]
  have hAbal (j : ℕ) (hj : j < J) : WitnessGridChartBalanced (A j) := by
    cases j with
    | zero => simp [A, WitnessGridChartBalanced]
    | succ j =>
      exact witnessGridChart_alternating_balanced Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1)) _
        (M.causalOutputCorrection_activeReadout Γ θ hθ grid κ C.ρ hρ j).1
  have herror' (j : ℕ) (hj : j < J) : ‖U j + A j -
      (input j).periodizedChart Γ phase hphase κ C.ρ (s j)
        (half_pos C.κ_pos).le hρ (hs j) (hf j hj)‖ ≤ E * δ * Real.exp (-c' * Real.sqrt (N * s j)) := by
    rw [← hchart j hj, add_sub_add_right_eq_sub]
    exact hwindErr j hj.le
  obtain ⟨_, _, hbulk, hrem⟩ := hVac D hI' g ζ input Λ C.ρ R δ hρ le_rfl hδ hM hsmall hreserve
    T hshape hsize θ hθ hτ Jstop (fun j hj => hscale j hj.le) hs₁ hshell
    hf hfin hfin' hnorm hnorm' hmargin hphase grid site t A shift U₀ rfl hhiStop hU₀ hAbal hshift
    herror' (fun j hj => (hseries j hj).2.1)
  have heq := (lastMode_sampledVacuum_eq_bare_add_absorbed Γ D.shell.p τ hτ grid g κ C.ρ
    s (fun _ => cGram) hρ hs ζ t A shift U₀ rfl).2.2.2.2 Jstop
  refine ⟨hU, hseries, hbulk, ?_⟩
  change ‖(∑ j ∈ Finset.range (Jstop + 1), ∑' r, vac j r) - _‖ ≤ _
  exact (congrArg (fun b : ℂ => ‖b - (rgTorusVolume T : ℂ) * Δvac‖) heq).trans_le hrem

end TiltedIsing.Impl.Transfer
