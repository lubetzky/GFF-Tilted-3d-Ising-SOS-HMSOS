-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackIteration
import all TiltedIsing.Impl.RG.RouteBReferenceNativeTrackIteration
import TiltedIsing.Impl.RG.RouteBReferenceNativeReceivingSymmetry
import TiltedIsing.Impl.Reference.NativeUVRawLimit
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

/-! # All-depth word comparison for the calibrated native marked track -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem maskedNativeCoordinates_of_reads {ι : Type*} (c t : ℝ) (j : ℕ)
    (Y : ι → Alg (irDim c t)) (X : Alg (irDim c t))
    (h : ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ,
      (∀ Z, read (nativeReceivingLowModeProjection c t j Z) = read Z) →
      HasSum (fun l => read (Y l)) (read (nativeReceivingLowModeProjection c t j X))) :
    ∀ z, HasSum (fun l => (basis _).coord z (nativeReceivingLowModeProjection c t j (Y l)))
      ((basis _).coord z (nativeReceivingLowModeProjection c t j X)) := by
  intro z
  let Q := nativeReceivingLowModeProjection c t j
  let read := (basis _).coord z ∘ₗ Q.toLinearMap
  have hMask (Z : Alg (irDim c t)) : read (Q Z) = read Z :=
    congrArg ((basis _).coord z) (nativeReceivingLowModeProjection_idempotent_at c t j Z)
  have hr := h read hMask
  rw [hMask X] at hr
  exact hr

/-- The ordinary word comparison used at a marked receiving step,
including its actual projected read and the uniform ordinary mass cap. -/
@[expose] def routeB_nativeOrdinaryTrackAt (D : AdaptedInfraredCutoffData) (g : ℂ)
    (κ ρ B : ℝ) (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (j : ℕ) : Prop :=
  let base := nativePositionOrdinaryTrackSeedLabels
  let L := (nativePositionTrackLabels base j).2
  let Y := nativePositionPlaneTrack base D g 1 0 V j
  let X := nativePositionTorusTrack base D g 0 U j
  let R := ((2 : ℝ)^j)⁻¹
  let c := packet7InitialRadius D
  let T (t : ℝ) := c/2*t
  ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
  nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (Y 0) ≤ ENNReal.ofReal (B * ‖g‖) ∧
  Tendsto (fun t => nativeJetFamilyMassAt (L.degree 0) (T t) κ ρ R R
    (L.directions 0) (X t 0 - Y 0)) atTop (𝓝 0) ∧
  (∀ᶠ t in atTop,
    let Z := nativePositionTorusTrackTarget D g 1 0 j t 0
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g t N) ≠ 0) ∧
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g t j)
      (substitute Z) n)‖) ∧
    ∀ k < j+1, nativeReceivingVacuum D g t k ≠ 0) ∧
  ∀ᶠ t in atTop, ∀ (ht : 0 < T t) (read : Alg (irDim c t) →ₗ[ℂ] ℂ),
    let Q := nativeReceivingLowModeProjection c t j
    (∀ Z, read (Q Z) = read Z) →
    HasSum (fun l => read (nativePositionTorusTrackRow base D j t ht 0 (X t) l))
      (read (Q (nativePositionTorusTrackTarget D g 1 0 j t 0)))

/-- One ordinary prefix and one choice of prices serve the full
native marked track for both chiralities. -/
theorem routeB_selectedNativeRestoredTrack_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      ∃ d κ ρ B : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20 * Real.sqrt G ≤ ρ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        ∃ (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U V j) ∧
          ∀ (w : ℤˣ) j, routeB_nativeRestoredTrackAt D g w κ ρ V j := by
  obtain ⟨S₀, hS₀, hOrd⟩ :=
    selectedNativeColumnOrdinaryPrefix_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hStep⟩ :=
    routeB_selectedNativeRestoredSuccessor_of_incoming support hsupport hPrinted
  refine ⟨min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W b s P hP G cap hcap
  obtain ⟨θ, Γ, capR, dR, hθ, hΓ, hcapR, hdR, hR⟩ :=
    hStep P (hP.trans (min_le_right ..))
  obtain ⟨dO, A, B, κO, ρ, hdO, hA, hB, hκO, hκcap, hρ, hρG, ordT, ordP, hCarry, hPrefix⟩ :=
    hOrd P (hP.trans (min_le_left ..)) (max G Γ) (min cap capR) (lt_min hcap hcapR)
  have hρΓ : 20 * Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right G Γ)) (by norm_num)).trans hρG
  have hρG' : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left G Γ)) (by norm_num)).trans hρG
  have hρ₁ : 1 ≤ ρ := by
    have hroot : 1 ≤ Real.sqrt Γ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΓ
    linarith only [hroot, hρΓ]
  obtain ⟨κB, dB, hκB, hdB, hBase⟩ := routeB_nativeRestoredTrackAt_zero_of_uv P ρ hρ₁
  obtain ⟨dE, hdE, hEven⟩ := routeB_selectedNativeInsertion_even_translate P
  obtain ⟨dQ, hdQ, hTurn⟩ := routeB_selectedNativeCalibratedRemainder_quarterTurn P
  obtain ⟨dU, hdU, hUV⟩ := selectedNativeUVInteractionLimit_eventually P
  let κ := min κO κB
  have hκ : 0 < κ := lt_min hκO hκB
  have hκO' : κ ≤ κO := min_le_left ..
  let d := min (min dO dR) (min (min dB dE) (min (min dQ dU) ((1/(8*θ))/B)))
  have hd : 0 < d := lt_min (lt_min hdO hdR)
    (lt_min (lt_min hdB hdE) (lt_min (lt_min hdQ hdU) (by positivity)))
  refine ⟨d, κ, ρ, B, hd, hκ, hκO'.trans (hκcap.trans (min_le_left ..)), hρ, hρG', hB, ?_⟩
  intro i g hg D
  simp only [d, lt_min_iff] at hg
  let gO : ball (0 : ℂ) dO := ⟨g, mem_ball_zero_iff.mpr hg.1.1⟩
  let base := nativePositionOrdinaryTrackSeedLabels
  let V := ordP i gO
  let c := packet7InitialRadius D
  let T (t : ℝ) := c/2*t
  let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
  let O (k : ℕ) := (nativePositionTrackLabels base k).2
  let Y (k : ℕ) := nativePositionPlaneTrack base D g 1 0 V k
  have hOrdMass (j : ℕ) : nativeJetPlaneFamilyMass ((O j).degree 0)
      κ ρ (R j) (R j) ((O j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) :=
    (nativeJetPlaneFamilyMass_mono_spatial _ (fun l => ⟨.inl ⟨0, (O j).positive 0 l⟩⟩)
      hκO' ρ (R j) (R j) ((O j).directions 0) (Y j 0)).trans (hPrefix i gO j).2.2.2.2
  have hOrdAt (j : ℕ) : routeB_nativeOrdinaryTrackAt D g κ ρ B (ordT i gO) V j := by
    obtain ⟨hz, hLog, hRead, hCmp, _⟩ := hPrefix i gO j
    refine ⟨hz, hOrdMass j, ?_, hLog, hRead⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp (fun _ => bot_le) ?_
    intro t
    exact nativeJetFamilyMassAt_mono_spatial ((O j).degree 0)
      (fun l => ⟨.inl ⟨0, (O j).positive 0 l⟩⟩) (T t) hκO' ρ (R j) (R j)
      ((O j).directions 0) _
  refine ⟨ordT i gO, V, hOrdAt, fun w j => ?_⟩
  induction j with
  | zero => exact hBase i g hg.2.1.1 w κ (min_le_right ..) V
  | succ j ih =>
    obtain ⟨u, hDirs₁, hMass₁, hCmp₁, hRead₁⟩ := ih
    obtain ⟨hz, _, hCmp₀, hLog, hRead₀⟩ := hOrdAt j
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels (O j) M
    let U₀ (t : ℝ) := nativePositionTorusTrack base D g 0 (ordT i gO) j t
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
      have h := (lt_div_iff₀ hB).mp hg.2.2.2
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hOrdMass j)).trans_lt ?_
      rw [mul_comm] at h
      exact h.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ]))
    have hT : Tendsto T atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id
    have hSize := hT.eventually_ge_atTop 1
    have hW := hUV i g (mem_ball_zero_iff.mpr hg.2.2.1.2) w
    have hResult := hR i g w j hg.1.2 hz (hPrefix i gO (j+1)).1 κ ρ hκ
      (hκO'.trans (hκcap.trans (min_le_right ..))) hρΓ L U plane hDirs hSmall hCmp (by
        filter_upwards [hLog, hRead₀, hRead₁, hSize, hW] with t hLog hRead₀ hRead₁ hSize hW
        intro ht
        let : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
        let Q := nativeReceivingLowModeProjection c t j
        obtain ⟨H, hH⟩ := hW
        refine ⟨(hRead₁ ht).1, (hEven i g hg.2.1.2 w t ht hSize j (T t)).1,
          (hEven i g hg.2.1.2 w t ht hSize j (T t)).2,
          routeB_nativeCalibratedRemainder_charge D g w t j,
          hTurn i g hg.2.2.1.1 w t ht hSize hH j,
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
