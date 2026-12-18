-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFieldMass
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
import Mathlib.Tactic

/-! # Guarded complex prefixes after cutoff removal -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The physical UV ball and the small ordinary cap along a varied prefix
supply analyticity and the nonzero vacua needed by the uniform tested bound.
The cap must hold at the same prefixes as the tested estimate. -/
theorem packet9SignedShellUniformRatioBall_of_physicalBall_prefixCap_and_testedBound
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ Γ t : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < t ∧
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ}
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
      (H κ δ B : ℝ) {r : ℝ} {σ : ℝ≥0},
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let z₀ (k : Fin (j + 1)) := nativeStepRatio D (g : ℂ) k
      let extend (z : Fin (j + 1) → ℂ) (k : ℕ) := z ⟨min k j, by omega⟩
      let X (L : ℝ) (z : Fin (j + 1) → ℂ) (k : ℕ) :=
        gmt20NativeShellInput Q c L (extend z k)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F k L 0)
      0 < δ → (∀ k, ‖z₀ k‖ + δ ≤ 1 / 2) → 16 * Real.sqrt Γ ≤ H → 0 ≤ κ →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      ‖(g : ℂ)‖₊ < σ → Packet9FourierSupportedIn r J →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ δ, ∀ k ≤ j,
        stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ k (fun S => (basis _).coord S (X L z k)) ≤
          ENNReal.ofReal t) →
      (∀ᶠ L : ℝ in atTop, ∀ z ∈ ball z₀ δ, ‖gmt20MixedDerivative
        (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g (extend z) F j L)‖ ≤ B) →
      Packet9SignedShellUniformRatioBall D g J j δ B := by
  obtain ⟨Γ, t, hΓ, hΓmax, ht, hVacuum⟩ :=
    packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap P
  refine ⟨Γ, t, hΓ, hΓmax, ht, ?_⟩
  intro i g m J j H κ δ B r σ D c Q F z₀ extend X hδ hCenter hH hκ hUV hg hJ hCap hTest
  refine ⟨hδ, ?_⟩
  have hSide := ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hStage := ((tendsto_const_mul_atTop_of_pos (stagedScale_pos j)).mpr
    tendsto_id).eventually_ge_atTop 1
  filter_upwards [hCap, hTest, hSide, hStage, eventually_gt_atTop (0 : ℝ)]
    with L hCapL hTestL hSideL hStageL hL
  have hFacts := packet9UV_supportedBallFacts D hL hJ
    (fun {n} w p => hUV hL hSideL w p) (packet9InitialDensity D g) (g : ℂ) hg
  refine ⟨analyticAt_pi_iff.mpr hFacts.2.1, ?_⟩
  intro z hz
  have hRatios (k : Fin (j+1)) : ‖z k‖ ≤ 1/2 := by
    have hk := (norm_le_pi_norm (z - z₀) k).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    calc
      ‖z k‖ ≤ ‖z k - z₀ k‖ + ‖z₀ k‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z k - z₀ k) (z₀ k)
      _ ≤ 1 / 2 := by
        change ‖z k - z₀ k‖ < δ at hk
        linarith [hCenter k]
  refine ⟨hRatios, ?_, hTestL z hz⟩
  intro k hk
  let w : Window := ⟨D, L, hL, 0⟩
  let A : PreparedCoords w := fun S => (basis _).coord S (X L z k)
  have hA := hCapL hL z hz k hk
  have hTame : A ∈ PreparedTame w :=
    preparedTame_of_stagedOrdinaryNuExt_lt_top w H κ k A (hA.trans_lt ENNReal.ofReal_lt_top)
  have hScale : stagedScale j ≤ stagedScale k := by
    unfold stagedScale
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hSidek := hStageL.trans (mul_le_mul_of_nonneg_right hScale hL.le)
  have hRead : packet9ShellOfCoordinates A = X L z k := by
    apply (basis _).ext_elem_iff.mpr
    intro S
    exact stagedShell_coord w A S
  have hv := hVacuum i L hL 0 k (extend z k) (hRatios _) hSidek H κ hH hκ A hTame hA
  rw [hRead] at hv
  exact hv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
