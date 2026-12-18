-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
import all TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
import TiltedIsing.Impl.RG.RouteBReferenceNativeReceivingSymmetry
import TiltedIsing.Impl.Reference.NativeUVRawLimit

/-! # The restored marked track on supplied ordinary receiving words -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The marked receiving induction keeps the ordinary plane and torus
seeds supplied by the caller throughout the native transfers. -/
theorem routeB_selectedNativeRestoredTrack_of_comparedOrdinary
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
      ∀ ρ, 1 ≤ ρ → 20 * Real.sqrt Γ ≤ ρ →
      ∃ κ₀ d : ℝ, 0 < κ₀ ∧ κ₀ ≤ cap ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ κ B : ℝ, 0 < κ → κ ≤ κ₀ → 0 < B → B*‖g‖ ≤ 1/(8*θ) →
        let D := packet7C3SelectedChart P i
        ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B ordT V j) →
          ∀ (w : ℤˣ) j, routeB_nativeRestoredTrackAt D g w κ ρ V j := by
  obtain ⟨S, hS, hStep⟩ :=
    routeB_selectedNativeRestoredSuccessor_of_incoming support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hP
  obtain ⟨θ, Γ, cap, dR, hθ, hΓ, hcap, hdR, hR⟩ := hStep P hP
  refine ⟨θ, Γ, cap, hθ, hcap, ?_⟩
  intro ρ hρ hρΓ
  obtain ⟨κB, dB, hκB, hdB, hBase⟩ := routeB_nativeRestoredTrackAt_zero_of_uv P ρ hρ
  obtain ⟨dE, hdE, hEven⟩ := routeB_selectedNativeInsertion_even_translate P
  obtain ⟨dQ, hdQ, hTurn⟩ := routeB_selectedNativeCalibratedRemainder_quarterTurn P
  obtain ⟨dU, hdU, hUV⟩ := selectedNativeUVInteractionLimit_eventually P
  let d := min dR (min (min dB dE) (min dQ dU))
  refine ⟨min cap κB, d, lt_min hcap hκB, min_le_left ..,
    lt_min hdR (lt_min (lt_min hdB hdE) (lt_min hdQ hdU)), ?_⟩
  intro i g hg κ B hκ hκcap hB hSmall D ordT V hOrdAt w j
  simp only [d, lt_min_iff] at hg
  let base := nativePositionOrdinaryTrackSeedLabels
  let c := packet7InitialRadius D
  let T (t : ℝ) := c/2*t
  let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
  let O (k : ℕ) := (nativePositionTrackLabels base k).2
  let Y (k : ℕ) := nativePositionPlaneTrack base D g 1 0 V k
  have hOrdMass (j : ℕ) : nativeJetPlaneFamilyMass ((O j).degree 0)
      κ ρ (R j) (R j) ((O j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) :=
    (hOrdAt j).2.1
  induction j with
  | zero => exact hBase i g hg.2.1.1 w κ (hκcap.trans (min_le_right ..)) V
  | succ j ih =>
    obtain ⟨u, hDirs₁, hMass₁, hCmp₁, hRead₁⟩ := ih
    obtain ⟨hz, _, hCmp₀, hLog, hRead₀⟩ := hOrdAt j
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels (O j) M
    let U₀ (t : ℝ) := nativePositionTorusTrack base D g 0 ordT j t
    let U (t : ℝ) := nativeColumnWords (O j) M (U₀ t 0) (u t)
    let F := nativeColumnWords (O j) M (Y j 0) (routeB_nativeRestoredPlaneTrack D g w V j 1)
    have hMass (m : Fin 2) :
        nativeJetPlaneFamilyMass (L.degree m) κ ρ (R j) (R j) (L.directions m) (F m) < ⊤ := by
      fin_cases m
      · exact (hOrdMass j).trans_lt ENNReal.ofReal_lt_top
      · exact hMass₁
    let plane : NativePositionPlaneWords L κ ρ (R j) := fun m => ⟨F m, hMass m⟩
    have hDirs m : ∀ l k, (L.directions m l k).length ≤ 2 := by
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
      · exact hDirs₁
    have hCmp (m : Fin 2) : Tendsto (fun t => nativeJetFamilyMassAt (L.degree m) (T t)
        κ ρ (R j) (R j) (L.directions m) (U t m - (plane m).val)) atTop (𝓝 0) := by
      fin_cases m
      · exact hCmp₀
      · exact hCmp₁
    have hSmall : (nativeJetPlaneFamilyMass (L.degree 0) κ ρ (R j) (R j)
        (L.directions 0) (plane 0).val).toReal < 1/(4*θ) := by
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hOrdMass j)).trans_lt ?_
      exact hSmall.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ]))
    have hT : Tendsto T atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id
    have hSize := hT.eventually_ge_atTop 1
    have hW := hUV i g (mem_ball_zero_iff.mpr hg.2.2.2) w
    have hResult := hR i g w j hg.1 hz (hOrdAt (j+1)).1 κ ρ hκ
      (hκcap.trans (min_le_left ..)) hρΓ L U plane hDirs hSmall hCmp (by
        filter_upwards [hLog, hRead₀, hRead₁, hSize, hW] with t hLog hRead₀ hRead₁ hSize hW
        intro ht
        let : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
        let Q := nativeReceivingLowModeProjection c t j
        obtain ⟨H, hH⟩ := hW
        refine ⟨(hRead₁ ht).1, (hEven i g hg.2.1.2 w t ht hSize j (T t)).1,
          (hEven i g hg.2.1.2 w t ht hSize j (T t)).2,
          routeB_nativeCalibratedRemainder_charge D g w t j,
          hTurn i g hg.2.2.1 w t ht hSize hH j,
          hLog.1, fun k hk => hLog.2.2 k (hk.trans (Nat.lt_succ_self j)), hLog.2.1, ?_⟩
        intro m
        fin_cases m
        · exact maskedNativeCoordinates_of_reads c t j
            (nativePositionTorusTrackRow base D j t Fact.out 0 (U₀ t)) _ (hRead₀ Fact.out)
        · exact maskedNativeCoordinates_of_reads c t j _ _ (hRead₁ ht).2)
    obtain ⟨v, hDirs', hMass', hCmp', hRead'⟩ := hResult
    have hRNext : ((2 : ℝ)^(j+1))⁻¹ = R j / 2 := by
      simp only [R, pow_succ, mul_inv_rev]
      ring
    refine ⟨v, hDirs', ?_, ?_, ?_⟩
    · rw [hRNext]
      exact hMass'
    · simp only [hRNext]
      exact hCmp'
    · exact hRead'.mono fun t ht hp => ⟨Or.inr (ht hp).1, (ht hp).2⟩

end TiltedIsing.Impl.Reference.Packet7R1
