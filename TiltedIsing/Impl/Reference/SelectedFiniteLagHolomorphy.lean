-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagFiniteHolomorphy
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.SelectedAllDepthComparison
import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.Reference.NativeUVCalibrationHolomorphy
import TiltedIsing.Impl.Reference.NativeUVSourceHolomorphy
import TiltedIsing.Impl.Reference.QuarticRestartReadouts
import TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients
import TiltedIsing.Impl.Reference.PositionUVKineticDiscBound
import Mathlib.Tactic

/-! # Finite-volume holomorphy of the actual selected lag columns -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On the selected member, the finite-period signed lag reads are
holomorphic on one disc. At each fixed depth the period threshold
precedes the coupling and includes the maximal lag with the UV column. -/
theorem selectedNativeFiniteLag_analyticOnNhd_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d > 0, ∀ i (w : ℤˣ) (j l : ℕ), ∀ᶠ L : ℝ in atTop,
        AnalyticOnNhd ℂ (fun g => nativeBirthColumn (D i) g w L j (j-l) +
          if l = j then nativeInitialColumn (D i) g w L j else 0) (ball 0 d) := by
  obtain ⟨S₁,hS₁,hVacua⟩ := selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂,hS₂,hCarry⟩ := selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D
  obtain ⟨v,hv,hV⟩ := hVacua P (hs.trans (min_le_left ..))
  obtain ⟨a,A,ha,hA,hA'⟩ := hCarry P (hs.trans (min_le_right ..))
  obtain ⟨z,hz,hZ⟩ := selectedNativeInitialRatio_differentiableOn_disc P
  obtain ⟨o,ho,hO⟩ := selectedNativeUV_readout_analyticOnNhd_on_disc P
  obtain ⟨u,hu,hU⟩ := selectedNativeUVSource_readout_analyticOnNhd_on_disc P
  obtain ⟨q,hq,hQ⟩ := selectedNativeInitialCalibration_analyticOnNhd_on_disc P
  let d := min v (min a (min z (min o (min u q))))
  have hd : 0 < d := lt_min hv (lt_min ha (lt_min hz (lt_min ho (lt_min hu hq))))
  refine ⟨d,hd,?_⟩
  intro i w j l
  let c := packet7InitialRadius (D i)
  let Q := packet7C3Parameters (D i)
  let V (k : ℕ) (g : ℂ) := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g k
  let ratio (k : ℕ) (g : ℂ) := nativeStepRatio (D i) g k
  have hSmall (k : ℕ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :
      ‖ratio k g‖ ≤ 1/201 :=
    (hV i).1 g (ball_subset_ball (by dsimp [d]; simp) hg) k
  have hDiv k g (hg : g ∈ ball (0 : ℂ) d) : nativeDivisor (D i) g k ≠ 0 := by
    change 1 + ratio k g ≠ 0
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left]
    exact (hSmall k g hg).trans_lt (by norm_num)
  have hCov k g (hg : g ∈ ball (0 : ℂ) d) (p : ℝ × ℝ) :
      1 + ratio k g * (Q.irCutoff c k p : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Q.irCutoff_mem c k p).1]
    exact (mul_le_mul (hSmall k g hg) (Q.irCutoff_mem c k p).2 (Q.irCutoff_mem c k p).1
      (by norm_num)).trans_lt (by norm_num)
  have hRat (k : ℕ) : AnalyticOnNhd ℂ (ratio k) (ball 0 d) := by
    cases k with
    | zero =>
      exact ((hZ i).analyticOnNhd isOpen_ball).mono (ball_subset_ball (by dsimp [d]; simp))
    | succ k =>
      have hsub : ball (0 : ℂ) d ⊆ ball 0 a := ball_subset_ball (by dsimp [d]; simp)
      have h := (((hA' i).2.1 k).mono hsub).analyticOnNhd isOpen_ball
      intro g hg
      have hne : nativeCarry (D i) k g ≠ 0 := inv_ne_zero (hDiv (k+1) g hg)
      have ha' : AnalyticAt ℂ (fun g => (nativeCarry (D i) k g)⁻¹ - 1) g :=
        ((h g hg).inv hne).sub analyticAt_const
      exact ha'.congr (Eventually.of_forall fun g => by simp [nativeCarry, nativeDivisor, ratio, nativeStepRatio])
  have hV' (k : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => read (V k g L)) (ball 0 d) :=
    packet7C3NativeReadouts_analyticOnNhd_of_prefixGuards (D i) d
      ((hO i).mono fun L hL read => (hL read).mono (ball_subset_ball (by dsimp [d]; simp)))
      hRat (fun k g hg => ⟨hDiv k g hg, hCov k g hg⟩)
      (fun k => ((hV i).2 k).mono fun L hL g hg => hL g (ball_subset_ball (by dsimp [d]; simp) hg))
      k
  have hOrd : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j+1),
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        AnalyticOnNhd ℂ (fun g => read (V k g L)) (ball 0 d) := by
    rw [eventually_all_finset]
    exact fun k _ => hV' k
  have hVac : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j+1),
      ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum (D i) g L k ≠ 0 := by
    rw [eventually_all_finset]
    exact fun k _ => ((hV i).2 k).mono fun L hL g hg => hL g (ball_subset_ball (by dsimp [d]; simp) hg)
  filter_upwards [hOrd, hVac, hU i] with L hOrdL hVacL hUL
  intro g hg
  have hgq : g ∈ ball (0 : ℂ) q := ball_subset_ball (by dsimp [d]; simp) hg
  have hgu : g ∈ ball (0 : ℂ) u := ball_subset_ball (by dsimp [d]; simp) hg
  exact nativeFiniteLag_analyticAt_of_readGuards (D i) w L j l
    (fun k hk read => hOrdL k (Finset.mem_range_succ_iff.mpr hk) read g hg)
    (fun k _ => ⟨hRat k g hg, hDiv k g hg⟩)
    (fun k _ => hCov k g hg)
    (fun k hk => hVacL k (Finset.mem_range_succ_iff.mpr hk) g hg)
    (fun read => (hUL w).2 read g hgu) ((hQ i w).1 g hgq) ((hQ i w).2 g hgq)

end TiltedIsing.Impl.Reference.Packet7R1
