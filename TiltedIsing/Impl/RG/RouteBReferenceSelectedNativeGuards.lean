-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed
import TiltedIsing.Impl.Reference.SelectedColumnOrdinaryPrefix
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # Native vacuum and divisor guards on the selected Route B member -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open Weak51.FiniteWindow.TwoRun.PlaneContract
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On one disc of the selected member, the native prefix supplies the
UV and receiving-vacuum guards of the signed diagonal comparison. -/
theorem routeB_selectedNativeGuards_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let N := packet7C3Parameters D
        let R := packet7InitialRadius D
        let U := gmt20NativePotential N packet7C3UVProfile R packet7Gaussian g
        (∃ L₀, vacuumRatio D g L₀) ∧
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) ∧
        (∀ w, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) ∧
        ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
          ∀ᶠ L : ℝ in atTop,
            (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight N packet7C3UVProfile
              R packet7Gaussian g L M) ≠ 0) ∧
            (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
            Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
              (substitute (gmt20NativeShellInput N R L (nativeStepRatio D g j) (U j L))) n)‖) := by
  obtain ⟨S, hS, hOrd⟩ := selectedNativeColumnOrdinaryPrefix_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d₀, _, _, _, _, hd₀, _, _, _, _, _, _, _, _, _, hRun⟩ := hOrd P hs 1 1 one_pos
  obtain ⟨d₁, hd₁, hCal⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
  intro i g hg D N R U
  have hgNorm : ‖(g : ℂ)‖ < min d₀ d₁ := by simpa only [Complex.norm_real] using hg
  let g' : ball (0 : ℂ) d₀ := ⟨g, mem_ball_zero_iff.mpr (hgNorm.trans_le (min_le_left ..))⟩
  have h₁ : (g : ℂ) ∈ ball (0 : ℂ) d₁ := mem_ball_zero_iff.mpr (hgNorm.trans_le (min_le_right ..))
  have hz (j : ℕ) := (hRun i g' j).1
  have hq (w : ℤˣ) := (hCal i w (g : ℂ) h₁).2.1
  have huv := (hRun i g' 0).2.1.mono fun _ h => h.1
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp huv
  refine ⟨⟨L₀, ⟨(hz 0).trans (by norm_num), hL₀⟩, fun j => (hz j).trans (by norm_num), ?_⟩,
    ?_, hq, ?_⟩
  · intro w
    simpa only [packet9InitialDensity, packet7C3ComplexOutgoingDensity_real] using hq w
  · intro k
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k =>
        exact nativeDivisor_ne_zero_of_stepRatio_le D (g : ℂ) (k+1) ((hz (k+1)).trans (by norm_num))
  · intro j
    refine ⟨hz j, (hRun i g' j).2.1.mono ?_⟩
    intro L h
    refine ⟨h.1, fun k hk => h.2.2 k (hk.trans (Nat.lt_succ_self j)), ?_⟩
    simpa only [U, N, R, nativePositionTorusTrackTarget, Nat.zero_add, ite_true] using h.2.1

end TiltedIsing.Impl.Reference.Packet7R1
