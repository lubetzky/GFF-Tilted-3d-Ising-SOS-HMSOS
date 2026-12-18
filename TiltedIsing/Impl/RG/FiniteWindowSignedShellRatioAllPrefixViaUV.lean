-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioAllPrefixAssembly
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioViaUV
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCutoffCap
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointShellAnalytic
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVSubjets
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import Mathlib.Tactic

/-! # The transported finite-window shell limit through every prefix -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The staged ordinary cap is monotone in its threshold. -/
theorem packet9StagedOrdinaryCap_mono {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} {H κ t₁ t₂ : ℝ} (h : t₁ ≤ t₂)
    (hCap : Packet9StagedOrdinaryCap D u J H κ t₁) : Packet9StagedOrdinaryCap D u J H κ t₂ := by
  refine hCap.mono fun L hL hL0 => (hL hL0).mono fun M hM j hj => ?_
  exact (hM j hj).trans (ENNReal.ofReal_le_ofReal h)

/-- The finite-window UV-first limit of the actual signed shell at every prefix, from the
uniform ratio ball (`packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes`), the
fixed-period cutoff limit of the signed scalar readout at the period-dependent ratios, and the
plane shell limit. -/
theorem packet9SignedShell_viaUVEventually_of_cutoffSeed_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t H₀ κ₀ : ℝ, 0 < t ∧ 0 < κ₀ ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (hm : 0 < m)
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (H κ : ℝ)
        {r : ℝ} {σ : ℝ≥0} (B : ℕ → ℝ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let z₀ (l : Fin (j + 1)) := nativeStepRatio D (g : ℂ) l
      H₀ ≤ H → 0 ≤ κ → κ ≤ κ₀ →
      (∀ l : Fin (j + 1), ‖z₀ l‖ < 1 / 201) →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      ‖(g : ℂ)‖₊ < σ → Packet9FourierSupportedIn r J →
      (∀ l : Fin (j + 1), Tendsto (fun L => Z l L) atTop (𝓝 (z₀ l))) →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D, L, h, M⟩ g) →
      Packet9StagedOrdinaryCap D g J H κ (t / 2) →
      Packet9StagedOrdinaryCap D g J (2 * H) κ (t / 2) →
      Packet9JointStopVacua D g J →
      Packet9StagedInitialJetEstimates D g J (2 * H) B →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ k < j + 1,
        Tendsto (fun M : ℕ => zAt ⟨D, L, h, M⟩ g k) atTop (𝓝 (Z k L))) →
      Packet9PlaneShellLimits D g J →
      ViaUVEventually (fun L h M => gmt20MixedDerivative
        (shell ⟨D, L, h, M⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
        (packet9PlaneShell D g J j) := by
  classical
  obtain ⟨t₄, H₄, κ₄, ht₄, hκ₄, hBallThm⟩ := packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes P
  obtain ⟨Γv, tv, hΓv, -, htv, hVacNe⟩ := packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap P
  obtain ⟨tcut, htcut, hCutCap⟩ := packet9FixedPrefix_signedOrdinaryCap_of_cutoffCap P
  let t := min t₄ (min (2 * tv) (2 * tcut))
  have ht : 0 < t := lt_min ht₄ (lt_min (by positivity) (by positivity))
  refine ⟨t, max H₄ (max (16 * Real.sqrt Γv) (20 * Real.sqrt stagedWordConst)), κ₄, ht, hκ₄, ?_⟩
  intro i g m hm J j H κ r σ B Z D c z₀ hH hκ hκ₄' hzStrict hBall hg hJ hZ hGuard hCapH hCap2H
    hVac hInit hCutoffZ hPlane
  have hH4 : H₄ ≤ H := (le_max_left _ _).trans hH
  have hHv : 16 * Real.sqrt Γv ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hH20 : 20 * Real.sqrt stagedWordConst ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have ht_t₄ : t ≤ t₄ := min_le_left _ _
  have ht_tv : t / 2 ≤ tv := by
    have h2 : t ≤ 2 * tv := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ht_tc : t / 2 ≤ tcut := by
    have h2 : t ≤ 2 * tcut := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨δ, C, hBall'⟩ := hBallThm i g hm J j H κ B Z hH4 hκ hκ₄' hzStrict hBall hg hJ hZ hGuard
    (packet9StagedOrdinaryCap_mono (by linarith) hCapH)
    (packet9StagedOrdinaryCap_mono (by linarith) hCap2H) hVac hInit hCutoffZ
  have hSide := ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hStage := ((tendsto_const_mul_atTop_of_pos (stagedScale_pos j)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hCutoff : ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
      (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
        (fun M => (basis (irDim c L)).coord S
          (logNormalized (W ⟨D, L, h, M⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g))
            0 0)))
        atTop (𝓝 ((basis (irDim c L)).coord S (gmt20SignedPotential (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g (fun l => Z l L)
          (packet9BareProfileFourier J (packet9InitialDensity D g)) 0 L 0)))) ∧
      (∀ k < j + 1, Tendsto (fun M => zAt ⟨D, L, h, M⟩ g k) atTop (𝓝 (Z k L))) := by
    filter_upwards [hCutoffZ, hSide] with L hL hSideL h
    exact ⟨tendsto_pi_nhds.mp (selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L h
      (hBall h hSideL Fin.elim0 Fin.elim0) hg _).2, hL h⟩
  have hCut := hCutCap i g J (j + 1) Z H κ (t / 2) hH20 hκ ht_tc hGuard
    (packet9StagedOrdinaryCap_mono le_rfl hCapH) hVac hCutoff
  have hRat : ∀ᶠ L : ℝ in atTop, ∀ l : Fin (j + 1), ‖Z l L‖ < 1 / 201 :=
    Filter.eventually_all.2 fun l => (hZ l).norm.eventually (eventually_lt_nhds (hzStrict l))
  refine packet9SignedShell_viaUVEventually_of_ratioBall_and_plane D g J j Z
    (fun k hk => hZ ⟨k, Nat.lt_succ_of_le hk⟩) hBall' hPlane ?_
  filter_upwards [hCut, hCutoffZ, hSide, hStage, hRat] with L hCutL hZL hSideL hStageL hRatL hL
  have hFacts := packet9UV_supportedBallFacts D hL hJ (fun {n} w p => hBall hL hSideL w p)
    (packet9InitialDensity D g) (g : ℂ) hg
  have hUVv := selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL
    (hBall hL hSideL Fin.elim0 Fin.elim0) hg (packet9BareProfileFourier J (packet9InitialDensity D g))
  have hStageAt (k : ℕ) (hk : k ≤ j) : 1 ≤ stagedScale k * L :=
    hStageL.trans (mul_le_mul_of_nonneg_right (by
      unfold stagedScale
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)) hL.le)
  have hVacZ : ∀ k ≤ j, scalarPart (integrate
      ((packet7C3Parameters D).shellCovariance c L k (Z k L))
      (gmt20NativeShellInput (packet7C3Parameters D) c L (Z k L)
        (gmt20SignedPotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
          (fun l => Z l L) (packet9BareProfileFourier J (packet9InitialDensity D g)) k L 0))) ≠ 0 := by
    intro k hk
    have hc := hCutL hL k (Nat.lt_succ_of_le hk)
    have hT := preparedTame_of_stagedOrdinaryNuExt_lt_top ⟨D, L, hL, 0⟩ H κ k _
      (hc.trans_lt ENNReal.ofReal_lt_top)
    have h := hVacNe i L hL 0 k (Z k L) ((hRatL ⟨k, Nat.lt_succ_of_le hk⟩).le.trans (by norm_num))
      (hStageAt k hk) H κ hHv hκ _ hT (hc.trans (ENNReal.ofReal_le_ofReal ht_tv))
    rwa [show packet9ShellOfCoordinates _ = _ from ofCoordinates_coord _] at h
  exact shell_tendsto_of_uvJets_and_signedVacua D g L hL j _ (fun l => Z l L)
    (fun k hk => (hRatL ⟨k, Nat.lt_succ_of_le hk⟩).le.trans (by norm_num)) hVacZ
    (fun k hk => hZL hL k (Nat.lt_succ_of_le hk)) hUVv.1 (analyticAt_pi_iff.mpr hFacts.2.1) hUVv.2
    (packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D hBall hL hSideL hJ g hg)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
