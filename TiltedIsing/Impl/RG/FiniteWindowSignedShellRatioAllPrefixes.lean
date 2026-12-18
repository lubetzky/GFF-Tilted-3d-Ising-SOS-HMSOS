-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioBallStep
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioPrefixInduction
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioSeedPrices
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCutoffCap
import Mathlib.Tactic

/-! # The ordinary cap on a ratio ball through every positive prefix -/

public section

open Filter Metric MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The signed potential at stage zero is the signed UV potential. -/
theorem gmt20SignedPotential_zero_eq (P : GMT20Parameters) (c : ℝ) (g : ℂ) {m : ℕ}
    (F : Fourier m) (z : ℕ → ℂ) (L : ℝ) (a : Fin m → ℂ) :
    gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F 0 L a =
      gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L a := rfl

/-- The ordinary cap passes through every prefix of the complex ratio ball. -/
theorem packet9OrdinaryCap_on_ratioBall_allPrefixes
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ κ₀ Γ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ}
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (H κ t : ℝ)
        {r : ℝ} {σ : ℝ≥0} (B : ℕ → ℝ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let c := packet7InitialRadius D
      let z₀ (l : Fin (j + 1)) := nativeStepRatio D (g : ℂ) l
      let extend (z : Fin (j + 1) → ℂ) (l : ℕ) := z ⟨min l j, by omega⟩
      let U (L : ℝ) (hL : 0 < L) (z : Fin (j + 1) → ℂ) (l : ℕ) (a : Fin m → ℂ) :
          PreparedCoords ⟨D, L, hL, 0⟩ := fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (extend z l)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F l L a))
      0 < t → t ≤ t₀ → 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ H →
      20 * Real.sqrt stagedWordConst ≤ H →
      ‖nativeStepRatio D (g : ℂ) 0‖ ≤ 1 / 4 →
      (∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z₀ l‖ ≤ 1 / 16) →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      ‖(g : ℂ)‖₊ < σ → Packet9FourierSupportedIn r J →
      (∀ l : Fin (j + 1), Tendsto (fun L => Z l L) atTop (𝓝 (z₀ l))) →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D, L, h, M⟩ g) →
      Packet9StagedOrdinaryCap D g J H κ (t / 2) →
      Packet9StagedOrdinaryCap D g J (2 * H) κ (t / 2) →
      Packet9JointStopVacua D g J →
      Packet9StagedInitialJetEstimates D g J (2 * H) B →
      (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
        (∀ S : Finset (Fin (4 * irDim c L)), Tendsto
          (fun M => (basis (irDim c L)).coord S (logNormalized (W ⟨D, L, h, M⟩ g F 0 0)))
          atTop (𝓝 ((basis (irDim c L)).coord S (gmt20SignedPotential Q packet7C3UVProfile c
            packet7Gaussian g (fun l => Z l L) F 0 L 0)))) ∧
        (∀ k < j + 1, Tendsto (fun M => zAt ⟨D, L, h, M⟩ g k) atTop (𝓝 (Z k L)))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ l ≤ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ ε,
        stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ l (U L hL z l 0) ≤ ENNReal.ofReal t := by
  obtain ⟨t₀₁, κ₀, Γ, ht₀₁, hκ₀, hΓ, hBallStep⟩ := packet9OrdinaryCap_ballStep P
  obtain ⟨t₀₂, ht₀₂, hCutCap⟩ := packet9FixedPrefix_signedOrdinaryCap_of_cutoffCap P
  refine ⟨min t₀₁ (2 * t₀₂), κ₀, Γ, lt_min ht₀₁ (by positivity), hκ₀, hΓ, ?_⟩
  intro i g m J j H κ t r σ B Z D Q F c z₀ extend U ht htt hκ hκ₀' hH hH20 hz₀ hzSmall hBall hg hJ
    hZ hGuard hCapH hCap2H hVac hInit hCutoff
  have hΓH : 16 * Real.sqrt Γ ≤ H := hH
  have ht₁ : t ≤ t₀₁ := htt.trans (min_le_left _ _)
  have ht₂ : t / 2 ≤ t₀₂ := by
    have := htt.trans (min_le_right _ _)
    linarith
  have hCut := hCutCap i g J (j+1) Z H κ (t/2) hH20 hκ ht₂ hGuard hCapH hVac hCutoff
  have hCut0 : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨D, L, hL, M⟩ g 0) atTop (𝓝 (Z 0 L)) :=
    hCutoff.mono fun L hL h => (hL h).2 0 (Nat.succ_pos j)
  obtain ⟨δ, hδ, hδ₈, hOrd0, -⟩ := packet9SignedShellRatio_zero_preparedPrices_of_cutoffSeed D g J
    H κ t ht (r := r) (σ := σ) B (Z 0) hz₀ hBall hg hJ (hZ ⟨0, Nat.succ_pos j⟩) hCut0 hCap2H hInit
  let δ' : ℝ := min δ (1 / 32)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδδ : δ' ≤ δ := min_le_left _ _
  have hδ32 : δ' ≤ 1 / 32 := min_le_right _ _
  let Good (l : ℕ) (L : ℝ) (z : Fin (j + 1) → ℂ) : Prop :=
    ∀ hL : 0 < L, stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ l (U L hL z l 0) ≤ ENNReal.ofReal t
  have hBase : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ' ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball z₀ ε, Good 0 L z := by
    refine ⟨δ', hδ', le_rfl, hOrd0.mono fun L hL z hz hL₀ => ?_⟩
    have h0 : (⟨min 0 j, by omega⟩ : Fin (j + 1)) = ⟨0, Nat.succ_pos j⟩ := Fin.ext (Nat.zero_min j)
    have hz' : (fun _ : Fin 1 => extend z 0) ∈
        ball (fun _ : Fin 1 => nativeStepRatio D (g : ℂ) 0) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro _
      have h1 := (dist_le_pi_dist z z₀ ⟨0, Nat.succ_pos j⟩).trans_lt
        ((Metric.mem_ball.mp hz).trans_le hδδ)
      change dist (z ⟨min 0 j, by omega⟩) (nativeStepRatio D (g : ℂ) 0) < δ
      rw [h0]
      exact h1
    have hU0 : U L hL₀ z 0 0 = fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (extend z 0)
          (gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L 0)) := by
      funext S
      change (basis _).coord S (gmt20NativeShellInput Q c L (extend z 0)
        (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F 0 L 0)) = _
      rw [gmt20SignedPotential_zero_eq]
    rw [hU0]
    have h := hL hL₀ (fun _ => extend z 0) hz'
    simpa only [Q, c, F] using h
  have hz₀' (l : Fin (j + 1)) : ‖z₀ l‖ ≤ 1 / 4 := by
    by_cases hl : (l : ℕ) = 0
    · have : l = ⟨0, Nat.succ_pos j⟩ := Fin.ext hl
      subst this
      exact hz₀
    · exact (hzSmall l (Nat.pos_of_ne_zero hl)).trans (by norm_num)
  have hStep : ∀ k < j, ∀ ε : ℝ, 0 < ε → ε ≤ δ' →
      (∀ k' ≤ k, ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball z₀ ε, Good k' L z) →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball z₀ ε', Good (k+1) L z := by
    intro k hk ε hε hεδ hIH
    obtain ⟨ε', hε', hε'ε, h'⟩ := hBallStep i g J j k H κ t ε Z hk ht ht₁ hε
      (fun l => by linarith [hz₀' l, hεδ.trans hδ32])
      (fun l hl => by linarith [hzSmall l hl, hεδ.trans hδ32])
      hΓH hκ hκ₀' hZ (fun l hl => (hIH l hl).mono fun L h hL₀ z hz => h z hz hL₀)
      (hCut.mono fun L hL h => hL h (k+1) (by omega))
    exact ⟨ε', hε', hε'ε, h'.mono fun L h z hz hL₀ => h hL₀ z hz⟩
  obtain ⟨ε, hε, hεδ, hInd⟩ := ratioBall_prefix_induction (x := z₀) (δ := δ') Good hBase j hStep
  refine ⟨ε, hε, fun l hl => ?_⟩
  filter_upwards [hInd l hl] with L hL hL₀ z hz using hL z hz hL₀

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
