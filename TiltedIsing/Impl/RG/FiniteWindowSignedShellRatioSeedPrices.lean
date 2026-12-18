-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioSeedJets
import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTestedBound
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import Mathlib.Tactic

/-! # Uniform ordinary and marked preparation prices on the seed ratio ball -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem seed_preparation_price_on_ball
    (w : Window) (H κ t : ℝ) (ht : 0 < t) (z y : ℂ)
    (hz : ‖z‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2)
    (hDist : ‖z-y‖ * (4 * (2 * H)^2 + t + 1) ≤ t/2)
    (V : Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let prep (z : ℂ) : PreparedCoords w :=
      fun S => (basis _).coord S (gmt20NativeShellInput P c w.L z V)
    stagedOrdinaryNuExt w (2*H) κ 0 (prep y) ≤ ENNReal.ofReal (t/2) →
    stagedOrdinaryNuExt w H κ 0 (prep z) ≤ ENNReal.ofReal t := by
  intro P c prep hBase
  have h := packet9SignedShell_preparation_samePotential_cost_le w (2 * H) κ 0 z y hz hy V
  rw [mul_div_cancel_left₀ H (by norm_num : (2 : ℝ) ≠ 0)] at h
  refine h.trans ((add_le_add hBase (add_le_add le_rfl (mul_le_mul' le_rfl hBase))).trans ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖z-y‖),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [norm_nonneg (z-y)]

private theorem seed_twoRatios_on_ball
    {center y : ℂ} {δ : ℝ} (hCenter : ‖center‖ ≤ 1/4) (hδ : δ ≤ 1/8)
    (hy : ‖y - center‖ < δ) {z : Fin (0+1) → ℂ} (hz : z ∈ ball (fun _ => center) δ) :
    ‖z 0‖ ≤ 1/2 ∧ ‖y‖ ≤ 1/2 ∧ ‖z 0 - y‖ ≤ 2 * δ := by
  have hDist := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hDist
  have hz' : ‖z 0 - center‖ < δ := (norm_le_pi_norm (z - fun _ => center) 0).trans_lt hDist
  have h1 (x : ℂ) (hx : ‖x - center‖ < δ) : ‖x‖ ≤ 1/2 := by
    have h := norm_add_le (x - center) center
    rw [sub_add_cancel] at h
    linarith
  refine ⟨h1 _ hz', h1 _ hy, ?_⟩
  have h := norm_sub_le (z 0 - center) (y - center)
  rw [sub_sub_sub_cancel_right] at h
  linarith

private theorem seed_cap_at_period (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    {m : ℕ} (F : Fourier m) (H κ t : ℝ) (ht : 0 < t) (y z : ℂ)
    (hy : ‖y‖ ≤ 1/2) (hz : ‖z‖ ≤ 1/2)
    (hDist : ‖z-y‖ * (4*(2*H)^2+t+1) ≤ t/2)
    {σ : ℝ≥0} (hBall : Packet9UVPhysicalRescaledBallAt D L
      (Fin.elim0 : Fin 0 → ℤˣ) (Fin.elim0 : Fin 0 → ℤ × ℤ) σ) (hg : ‖(g : ℂ)‖₊ < σ) :
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L 0
    Tendsto (fun M => zAt (w M) g 0) atTop (𝓝 y) →
    (∀ᶠ M in atTop, 0 < jointStop (w M) ∧
      stagedOrdinaryNuExt (w M) (2*H) κ 0 (packet9PreparedShellCoordinates (w M) g F 0 0) ≤
        ENNReal.ofReal (t/2)) →
    stagedOrdinaryNuExt (w 0) H κ 0 (fun S =>
      (basis _).coord S (gmt20NativeShellInput Q c L z V)) ≤ ENNReal.ofReal t := by
  intro w Q c V hZ hSeed
  have hUV := selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL hBall hg F
  have hBase := packet9FixedPrefix_prepared_cap_of_cutoff_limit D g L hL (2*H) κ (t/2)
    F 0 y hy V hSeed hZ (tendsto_pi_nhds.mp hUV.2)
  exact seed_preparation_price_on_ball (w 0) H κ t ht z y hz hy hDist V hBase

private theorem seed_marks_at_period (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    (hSide : 1 ≤ (packet7InitialRadius D/2)*L) {m : ℕ}
    {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} (hJ : Packet9FourierSupportedIn r J)
    (H : ℝ) (B : ℕ → ℝ) (y z : ℂ) (hy : ‖y‖ ≤ 1/2) (hz : ‖z‖ ≤ 1/2)
    {σ : ℝ≥0} (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L → ∀ {n : ℕ}
      (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hg : ‖(g : ℂ)‖₊ < σ) :
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let V (a : Fin m → ℂ) := gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L a
    let prep (a : Fin m → ℂ) : PreparedCoords (w 0) :=
      fun S => (basis _).coord S (gmt20NativeShellInput Q c L z (V a))
    Tendsto (fun M => zAt (w M) g 0) atTop (𝓝 y) →
    (∀ᶠ M : ℕ in atTop, 0 < jointStop (w M) ∧
      ∀ k, 0 < k → ∀ a : Fin k → Fin m,
        packet9PreparedJetMass (w M) g F (stagedSeminormOf (w M) (2*H)) 0 a ≤ B k) →
    ∀ (p : OrderedFinpartition m) (a : Fin p.length),
      let Y := iteratedFDeriv ℂ (p.partSize a) prep 0 (fun q => Pi.single (p.emb a q) 1)
      Y ∈ PreparedTame (w 0) ∧ stagedSeminormOf (w 0) H 0 Y ≤ max 0 (B (p.partSize a)) := by
  intro w Q c F V prep hZ hSeed p a
  have hAt := packet9SignedShell_seedJetPrices_of_cutoff D hBall L hL hSide hJ g (2*H) hg
    y hy B hZ hSeed p a
  have hUV := packet9UV_supportedBallFacts D hL hJ (hBall hL hSide)
    (packet9InitialDensity D g) (g : ℂ) hg
  have hReg := preparedSignedPrefix_analyticAt (w 0) g F (fun _ => y) 0
    (analyticAt_pi_iff.mpr hUV.2.1) (fun _ _ => hy) (fun k hk => (Nat.not_lt_zero k hk).elim)
  have hJet := packet9SignedShell_preparation_samePotential_jet_le (w 0) (2*H) 0 z y hz hy
    (p.partSize_pos a) (fun q => Pi.single (p.emb a q) 1) V hReg.contDiffAt hAt.1
  rw [mul_div_cancel_left₀ H (by norm_num : (2 : ℝ) ≠ 0)] at hJet
  exact ⟨hJet.1, hJet.2.trans hAt.2⟩

/-- Fixed-period cutoff removal gives bounds on the actual prepared ordinary
seed and every marked seed jet on a common ball about the native ratio.
The cutoff-limit seed ratio may depend on the period. -/
theorem packet9SignedShellRatio_zero_preparedPrices_of_cutoffSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ) (ht : 0 < t)
    {r : ℝ} {σ : ℝ≥0} (B : ℕ → ℝ) (Z : ℝ → ℂ) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let c := packet7InitialRadius D
    let z₀ := nativeStepRatio D (g : ℂ) 0
    let V (L : ℝ) (a : Fin m → ℂ) := gmt20SignedUVPotential (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g F L a
    let prep (L : ℝ) (hL : 0 < L) (z : ℂ) (a : Fin m → ℂ) : PreparedCoords ⟨D,L,hL,0⟩ :=
      fun S => (basis _).coord S (gmt20NativeShellInput (packet7C3Parameters D) c L z (V L a))
    ‖z₀‖ ≤ 1/4 →
    (∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L → ∀ {n : ℕ}
      (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
    ‖(g : ℂ)‖₊ < σ → Packet9FourierSupportedIn r J →
    Tendsto Z atTop (𝓝 z₀) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨D,L,hL,M⟩ g 0) atTop (𝓝 (Z L))) →
    Packet9StagedOrdinaryCap D g J (2 * H) κ (t/2) →
    Packet9StagedInitialJetEstimates D g J (2 * H) B →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball (fun _ : Fin 1 => z₀) δ,
        stagedOrdinaryNuExt ⟨D,L,hL,0⟩ H κ 0 (prep L hL (z 0) 0) ≤ ENNReal.ofReal t) ∧
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball (fun _ : Fin 1 => z₀) δ,
        ∀ (p : OrderedFinpartition m) (a : Fin p.length),
        let Y := iteratedFDeriv ℂ (p.partSize a) (prep L hL (z 0)) 0 (fun q => Pi.single (p.emb a q) 1)
        Y ∈ PreparedTame ⟨D,L,hL,0⟩ ∧ stagedSeminormOf ⟨D,L,hL,0⟩ H 0 Y ≤ max 0 (B (p.partSize a))) := by
  intro F c z₀ V prep hz₀ hBall hg hJ hPeriod hCut hCap hInit
  have hSeed : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨D,L,hL,M⟩
      0 < jointStop w ∧ stagedOrdinaryNuExt w (2 * H) κ 0
        (packet9PreparedShellCoordinates w g F 0 0) ≤ ENNReal.ofReal (t/2) := by
    filter_upwards [hCap, packet8_fixedShell_eventually_lt_jointStop D 0] with L hCapL hStop hL
    filter_upwards [hCapL hL] with M hCapM
    exact ⟨hStop hL M, hCapM _ (hStop hL M)⟩
  let center (_ : Fin 1) := z₀
  let K := 4 * (2 * H)^2 + t + 1
  let δ := min (1/8 : ℝ) (t / (4 * K))
  have hK : 0 < K := by unfold K; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos ht (by positivity))
  have hδ₀ : δ ≤ 1/8 := min_le_left _ _
  have hδt : 2 * δ * K ≤ t / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * K)).mp (min_le_right (1/8 : ℝ) (t / (4 * K)))
    change δ * (4 * K) ≤ t at h
    nlinarith
  have hPeriod' : ∀ᶠ L : ℝ in atTop, ‖Z L - z₀‖ < δ :=
    (Metric.tendsto_nhds.mp hPeriod δ hδ).mono fun L hL => by
      simpa only [dist_eq_norm] using hL
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ (c/2)*L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
      tendsto_id).eventually_ge_atTop 1
  have hOrd : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball center δ,
      stagedOrdinaryNuExt ⟨D,L,hL,0⟩ H κ 0 (prep L hL (z 0) 0) ≤ ENNReal.ofReal t := by
    as_aux_lemma =>
      filter_upwards [hPeriod', hSide, hCut, hSeed] with L hNear hSideL hCutL hSeedL hL z hz
      obtain ⟨hz', hy, hDist⟩ := seed_twoRatios_on_ball hz₀ hδ₀ hNear hz
      exact seed_cap_at_period D g L hL F H κ t ht (Z L) (z 0) hy hz'
        ((mul_le_mul_of_nonneg_right hDist hK.le).trans hδt)
        (hBall hL hSideL Fin.elim0 Fin.elim0) hg (hCutL hL) (hSeedL hL)
  have hMarked : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball center δ,
      ∀ (p : OrderedFinpartition m) (a : Fin p.length),
      let Y := iteratedFDeriv ℂ (p.partSize a) (prep L hL (z 0)) 0 (fun q => Pi.single (p.emb a q) 1)
      Y ∈ PreparedTame ⟨D,L,hL,0⟩ ∧ stagedSeminormOf ⟨D,L,hL,0⟩ H 0 Y ≤ max 0 (B (p.partSize a)) := by
    as_aux_lemma =>
      filter_upwards [hPeriod', hSide, hCut, hSeed, hInit]
        with L hNear hSideL hCutL hSeedL hInitL hL z hz p a
      obtain ⟨hz', hy, _⟩ := seed_twoRatios_on_ball hz₀ hδ₀ hNear hz
      refine seed_marks_at_period D g L hL hSideL hJ H B (Z L) (z 0) hy hz' hBall hg
        (hCutL hL) ?_ p a
      filter_upwards [hSeedL hL, hInitL hL] with M hM hInitM
      exact ⟨hM.1, hInitM⟩
  exact ⟨δ, hδ, hδ₀, hOrd, hMarked⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
