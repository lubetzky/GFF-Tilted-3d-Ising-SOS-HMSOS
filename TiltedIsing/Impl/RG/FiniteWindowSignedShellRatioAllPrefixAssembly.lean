-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioAllPrefixes
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioMarkedPrefix
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioSeedPrices
import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTestedBound
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import Mathlib.Tactic

/-! # The uniform complex ratio ball through every positive prefix -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The actual signed shell at every prefix `j` has a guarded period-uniform bound on a positive
ball about the native ratios, from the ordinary cap on the cutoff windows at the field weight
`H` and `2H`, the cutoff convergence of the ratios and of the seed, the stage-zero jet estimates,
and strict smallness `1/201` of the native ratios. -/
theorem packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t H₀ κ₀ : ℝ, 0 < t ∧ 0 < κ₀ ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (hm : 0 < m)
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (H κ : ℝ)
        {r : ℝ} {σ : ℝ≥0} (B : ℕ → ℝ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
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
      ∃ δ C : ℝ, Packet9SignedShellUniformRatioBall D g J j δ C := by
  classical
  obtain ⟨t₀, κ₀, Γ, ht₀, hκ₀, hΓ, hAP⟩ := packet9OrdinaryCap_on_ratioBall_allPrefixes P
  obtain ⟨tc, htc, hCons⟩ := packet9SignedShellUniformRatioBall_of_physicalBall_prefixCap_and_markedJets P
  obtain ⟨Ac, Fc, tm, Γm, hAc, hFc, htm, hΓm, hMark⟩ := packet9SignedShell_markedJets_atPrefix P
  let t := min (min tc t₀) tm
  have ht : 0 < t := lt_min (lt_min htc ht₀) htm
  refine ⟨t, max (max (16 * Real.sqrt Γ) (20 * Real.sqrt stagedWordConst))
    (max (16 * Real.sqrt Γm) (16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)))), κ₀, ht, hκ₀, ?_⟩
  intro i g m hm J j H κ r σ B Z D Q F c z₀ hH hκ hκ₀' hzStrict hBall hg hJ hZ hGuard hCapH
    hCap2H hVac hInit hCutoffZ
  have hΓH : 16 * Real.sqrt Γ ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hH20 : 20 * Real.sqrt stagedWordConst ≤ H :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hΓmH : 16 * Real.sqrt Γm ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hΓcH : 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have ht_tc : t ≤ tc := (min_le_left _ _).trans (min_le_left _ _)
  have ht_t₀ : t ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have ht_tm : t ≤ tm := min_le_right _ _
  have hz₀ : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ 1 / 4 :=
    (hzStrict ⟨0, Nat.succ_pos j⟩).le.trans (by norm_num)
  have hzSmall : ∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z₀ l‖ < 1 / 201 := fun l _ => hzStrict l
  have hzSmall16 : ∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z₀ l‖ ≤ 1 / 16 := fun l hl =>
    (hzSmall l hl).le.trans (by norm_num)
  have hSide := ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hCutoff : ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
      (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
        (fun M => (basis (irDim c L)).coord S (logNormalized (W ⟨D, L, h, M⟩ g F 0 0)))
        atTop (𝓝 ((basis (irDim c L)).coord S (gmt20SignedPotential Q packet7C3UVProfile c
          packet7Gaussian g (fun l => Z l L) F 0 L 0)))) ∧
      (∀ k < j + 1, Tendsto (fun M => zAt ⟨D, L, h, M⟩ g k) atTop (𝓝 (Z k L))) := by
    filter_upwards [hCutoffZ, hSide] with L hL hSideL h
    exact ⟨tendsto_pi_nhds.mp (selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L h
      (hBall h hSideL Fin.elim0 Fin.elim0) hg F).2, hL h⟩
  obtain ⟨ε, hε, hCapAP⟩ := hAP i g J j H κ t B Z ht ht_t₀ hκ hκ₀' hΓH hH20 hz₀ hzSmall16 hBall hg
    hJ hZ hGuard hCapH hCap2H hVac hInit hCutoff
  have hCut0 : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨D, L, hL, M⟩ g 0) atTop (𝓝 (Z 0 L)) :=
    hCutoff.mono fun L hL h => (hL h).2 0 (Nat.succ_pos j)
  obtain ⟨δ, hδ, hδ8, -, hMarked0⟩ := packet9SignedShellRatio_zero_preparedPrices_of_cutoffSeed D g
    J H κ t ht (r := r) (σ := σ) B (Z 0) hz₀ hBall hg hJ (hZ ⟨0, Nat.succ_pos j⟩) hCut0 hCap2H hInit
  have hEvSmall : ∀ᶠ z in 𝓝 z₀, ∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z l‖ < 1 / 201 := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : 0 < (l : ℕ)
    · have hc : ContinuousAt (fun z : Fin (j + 1) → ℂ => ‖z l‖) z₀ :=
        (continuous_norm.comp (continuous_apply l)).continuousAt
      have h := hc.eventually_lt (continuousAt_const (y := (1 / 201 : ℝ))) (hzSmall l hl)
      exact h.mono fun z hz _ => hz
    · exact Eventually.of_forall fun z h => absurd h hl
  obtain ⟨η, hη, hηBall⟩ := Metric.eventually_nhds_iff_ball.mp hEvSmall
  let ε' : ℝ := min (min ε (min δ η)) (1 / 4)
  have hε' : 0 < ε' := lt_min (lt_min hε (lt_min hδ hη)) (by norm_num)
  have hε'ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε'δ : ε' ≤ δ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε'η : ε' ≤ η := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  have hz2 : ∀ z ∈ ball z₀ ε', ∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z l‖ ≤ 1 / 201 := fun z hz l hl =>
    (hηBall z (ball_subset_ball hε'η hz) l hl).le
  have hBallNorm : ∀ z ∈ ball z₀ ε', ∀ l : Fin (j + 1), ‖z l‖ ≤ ‖z₀ l‖ + ε' := by
    intro z hz l
    have h := (norm_le_pi_norm (z - z₀) l).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    have h2 := norm_add_le (z l - z₀ l) (z₀ l)
    rw [sub_add_cancel] at h2
    change ‖z l - z₀ l‖ < ε' at h
    linarith
  have hz1 : ∀ z ∈ ball z₀ ε', ∀ l : Fin (j + 1), ‖z l‖ ≤ 1 / 2 := by
    intro z hz l
    by_cases hl : 0 < (l : ℕ)
    · exact (hz2 z hz l hl).trans (by norm_num)
    · have : l = ⟨0, Nat.succ_pos j⟩ := Fin.ext (Nat.not_lt.mp hl |> Nat.le_zero.mp)
      subst this
      linarith [hBallNorm z hz ⟨0, Nat.succ_pos j⟩]
  have hCenter : ∀ l : Fin (j + 1), ‖z₀ l‖ + ε' ≤ 1 / 2 := by
    intro l
    by_cases hl : 0 < (l : ℕ)
    · linarith [hzSmall l hl]
    · have : l = ⟨0, Nat.succ_pos j⟩ := Fin.ext (Nat.not_lt.mp hl |> Nat.le_zero.mp)
      subst this
      linarith
  have hStage := ((tendsto_const_mul_atTop_of_pos (stagedScale_pos j)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hAll := (Filter.eventually_all_finset (Finset.range (j + 1))).2
    (fun l hl => hCapAP l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
  refine ⟨ε', _, hCons i g hm J j H κ ε' (r := r) (σ := σ)
    (stagedMarkedBound (stagedMarkedPrice Ac Fc) (fun n => max 0 (B n)) j) hε' hCenter hH20 hΓcH hκ
    hBall hg hJ ?_ ?_⟩
  · filter_upwards [hAll] with L hL hL0 z hz k hk
    exact (hL k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hL0 z
      (ball_subset_ball hε'ε hz)).trans (ENNReal.ofReal_le_ofReal ht_tc)
  · filter_upwards [hAll, hMarked0, hSide, hStage] with L hCapL hM0L hSideL hStageL hL z hz p a
    have hz0 : (fun _ : Fin 1 => z ⟨min 0 j, by omega⟩) ∈
        ball (fun _ : Fin 1 => nativeStepRatio D (g : ℂ) 0) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro _
      have h0 : (⟨min 0 j, by omega⟩ : Fin (j + 1)) = ⟨0, Nat.succ_pos j⟩ :=
        Fin.ext (Nat.zero_min j)
      have h1 := (dist_le_pi_dist z z₀ ⟨0, Nat.succ_pos j⟩).trans_lt
        ((Metric.mem_ball.mp hz).trans_le hε'δ)
      change dist (z ⟨min 0 j, by omega⟩) (nativeStepRatio D (g : ℂ) 0) < δ
      rw [h0]
      exact h1
    have hFacts := packet9UV_supportedBallFacts D hL hJ (fun {n} w p => hBall hL hSideL w p)
      (packet9InitialDensity D g) (g : ℂ) hg
    have hM0 := hM0L hL (fun _ : Fin 1 => z ⟨min 0 j, by omega⟩) hz0
    have hzε : z ∈ ball z₀ ε := ball_subset_ball hε'ε hz
    exact hMark i g F (fun l => z ⟨min l j, by omega⟩) j L hL H κ t (fun n => max 0 (B n)) ht
      ht_tm hΓmH hH20 hκ (fun l _ => hz1 z hz _)
      (fun l hl hl0 => hz2 z hz _ (by simp [min_eq_left hl]; omega)) hStageL
      (fun l hl => hCapL l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hL z hzε)
      (analyticAt_pi_iff.mpr hFacts.2.1) hFacts.1 (fun p a => (hM0 p a).2) p a

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
