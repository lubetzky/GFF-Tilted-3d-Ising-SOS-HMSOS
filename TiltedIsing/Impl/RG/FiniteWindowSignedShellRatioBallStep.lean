-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioPrefixStep
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryContinuity
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLastPreparation
import Mathlib.Tactic

/-! # One prefix step of the ordinary cap on the complex ratio ball -/

public section

open Filter Metric MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Small ordinary cost on the first `k + 1` prepared shells of a ball about the native ratios
and at the cutoff-removed ratios of every period gives the small ordinary cost of the next
prepared shell on a possibly smaller ball. The ordinary cost of the next shell on the larger
ball is bounded absolutely by the prefix step, and the cap at the cutoff-removed ratios fixes
the radius at which the absolute bound improves to the threshold. -/
theorem packet9OrdinaryCap_ballStep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ κ₀ Γ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (j k : ℕ) (H κ t ε : ℝ) (Z : ℕ → ℝ → ℂ),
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
      k < j → 0 < t → t ≤ t₀ → 0 < ε →
      (∀ l : Fin (j + 1), ‖z₀ l‖ + ε ≤ 1 / 2) →
      (∀ l : Fin (j + 1), 0 < (l : ℕ) → ‖z₀ l‖ + ε ≤ 1 / 9) →
      16 * Real.sqrt Γ ≤ H → 0 ≤ κ → κ ≤ κ₀ →
      (∀ l : Fin (j + 1), Tendsto (fun L => Z l L) atTop (𝓝 (z₀ l))) →
      (∀ l ≤ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ ε,
        stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ l (U L hL z l 0) ≤ ENNReal.ofReal t) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ (k+1)
        (fun S => (basis _).coord S (gmt20NativeShellInput Q c L (Z (k+1) L)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (fun l => Z l L) F
            (k+1) L 0))) ≤ ENNReal.ofReal (t / 2)) →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ ε',
        stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ (k+1) (U L hL z (k+1) 0) ≤ ENNReal.ofReal t := by
  obtain ⟨t₀, κ₀, Γ, ht₀, hκ₀, hΓ, hStep⟩ := packet9SignedShell_prefixStep_of_ordinaryCap P
  refine ⟨t₀, κ₀, Γ, ht₀, hκ₀, hΓ, ?_⟩
  intro i g m J j k H κ t ε Z D Q F c z₀ extend U hk ht htt hε hHalf hSmall hH hκ hκ₀' hZ hIH hCut
  have hk' : k + 1 ≤ j := hk
  have hIH' : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ ε, ∀ l ≤ k,
      stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ l (U L hL z l 0) ≤ ENNReal.ofReal t := by
    have h := (Filter.eventually_all_finset (Finset.range (k+1))).2
      (fun l hl => hIH l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
    filter_upwards [h] with L hL hL₀ z hz l hl
    exact hL l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hL₀ z hz
  have hStage := ((tendsto_const_mul_atTop_of_pos (stagedScale_pos k)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hBallNorm (z : Fin (j+1) → ℂ) (hz : z ∈ ball z₀ ε) (l : Fin (j+1)) :
      ‖z l‖ ≤ ‖z₀ l‖ + ε := by
    have h := (norm_le_pi_norm (z - z₀) l).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    have h2 := norm_add_le (z l - z₀ l) (z₀ l)
    rw [sub_add_cancel] at h2
    change ‖z l - z₀ l‖ < ε at h
    linarith
  have hPoint : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ ε,
      (∀ l ≤ k, scalarPart (integrate (Q.shellCovariance c L l (extend z l))
        (gmt20NativeShellInput Q c L (extend z l)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F l L 0))) ≠ 0) ∧
      stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ (k+1) (U L hL z (k+1) 0) ≤
        ENNReal.ofReal (16 * t + 8 * H ^ 2) := by
    filter_upwards [hIH', hStage] with L hL' hStageL hL z hz
    exact hStep i g F 0 k L hL (extend z) κ H t
      (fun l hl => (hBallNorm z hz _).trans (hHalf _))
      ((hBallNorm z hz _).trans (hSmall _ (by simp [min_eq_left hk'])))
      hStageL hκ hκ₀' hH ht htt (fun l hl => hL' hL z hz l hl)
  have hAbs : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      DifferentiableOn ℂ (fun z => U L hL z (k+1) 0) (ball z₀ ε) ∧
      ∀ z ∈ ball z₀ ε, stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ (k+1) (U L hL z (k+1) 0) ≤
        ENNReal.ofReal (16 * t + 8 * H ^ 2) := by
    filter_upwards [hPoint] with L hP hL
    refine ⟨fun z hz => ?_, fun z hz => (hP hL z hz).2⟩
    have h := packet9SignedPrepared_analyticAt_of_ratioPath ⟨D, L, hL, 0⟩ g F 0
      (fun l z => extend z l) z (k+1)
      (fun l _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (j+1) => ℂ)
        ⟨min l j, by omega⟩).analyticAt z)
      (fun l _ => (hBallNorm z hz _).trans (hHalf _))
      (fun l hl => (hP hL z hz).1 l (Nat.lt_succ_iff.mp hl))
    exact h.differentiableAt.differentiableWithinAt
  have hSmall' : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ (k+1)
        (U L hL (fun l : Fin (j+1) => Z l L) (k+1) 0) ≤ ENNReal.ofReal (t / 2) := by
    filter_upwards [hCut] with L hC hL
    have hx : extend (fun l : Fin (j+1) => Z l L) (k+1) = Z (k+1) L := by
      change Z (min (k+1) j) L = _
      rw [min_eq_left hk']
    have hp := gmt20SignedPotential_congr_ratios_before Q c (g : ℂ) F (k+1) L 0
      (z := extend (fun l : Fin (j+1) => Z l L)) (y := fun l => Z l L) (fun l hl => by
        change Z (min l j) L = _
        rw [min_eq_left (by omega)])
    have hEq : U L hL (fun l : Fin (j+1) => Z l L) (k+1) 0 = fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (Z (k+1) L)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (fun l => Z l L) F
            (k+1) L 0)) := by
      funext S
      change (basis _).coord S (gmt20NativeShellInput Q c L
        (extend (fun l : Fin (j+1) => Z l L) (k+1)) (gmt20SignedPotential Q packet7C3UVProfile c
          packet7Gaussian g (extend (fun l : Fin (j+1) => Z l L)) F (k+1) L 0)) = _
      rw [hx, hp]
    rw [hEq]
    exact hC hL
  exact packet9OrdinaryCap_on_ratioBall_of_absoluteBound D H κ (k+1)
    (fun L hL z => U L hL z (k+1) 0) hε (by positivity) ht (fun L => fun l : Fin (j+1) => Z l L)
    (tendsto_pi_nhds.mpr hZ) hAbs hSmall'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
