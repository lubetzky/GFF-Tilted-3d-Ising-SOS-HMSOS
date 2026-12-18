-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardCappedPlanePrefix
public import TiltedIsing.Impl.RG.WardFixedPlaneCenteredSeed
public import TiltedIsing.Impl.RG.WardPointShellFromTrackMass
import TiltedIsing.Impl.RG.WardFixedPlaneActivity
import TiltedIsing.Impl.RG.WardRetainedVacuumCompact
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Eventual Ward shell decay from the quantitative fixed-plane seed -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem eventually_large_for_fixed_stop
    (c : ℝ) (hc : 0 < c) (H : ℕ) (A : ℝ) :
    ∀ᶠ L : Ici (1 : ℝ) in atTop, A ≤ L.val ∧ 1 ≤ c/2*L.val ∧
      Real.pi/(2*c) < L.val/(2 : ℝ)^H := by
  let L₀ := max 1 (max A (max (2/c) (Real.pi/(2*c)*(2 : ℝ)^H+1)))
  filter_upwards [eventually_ge_atTop (⟨L₀, le_max_left _ _⟩ : Ici (1 : ℝ))] with L hL
  have h₂ : 2/c ≤ L.val := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have h₃ : Real.pi/(2*c)*(2 : ℝ)^H+1 ≤ L.val :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  refine ⟨((le_max_left _ _).trans (le_max_right _ _)).trans hL, ?_, ?_⟩
  · have hh := (div_le_iff₀ hc).mp h₂
    nlinarith only [hh]
  · exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

private theorem fixedPlaneTrimCost_le (η x : ℝ) (hη : 0 < η) (hx : η ≤ x) (hx' : x ≤ 2*η) :
    nativePositionPlaneTrimConstant x ≤
      1 + 4*((6 : ℕ).factorial : ℝ)/(η/2)^6*Real.exp (4*η) +
          4*((8 : ℕ).factorial : ℝ)/(η/2)^8*Real.exp (4*η) := by
  have hpos : 0 < x := hη.trans_le hx
  have hbound (p : ℕ) (hp : p ≠ 0) : nativePositionPlaneTrimCost x p ≤
      4*((2*p+4).factorial : ℝ)/(η/2)^(2*p+4)*Real.exp (4*η) := by
    unfold nativePositionPlaneTrimCost
    rw [ite_eq_right hp]
    exact mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
  unfold nativePositionPlaneTrimConstant
  exact add_le_add (add_le_add le_rfl (hbound 1 (by omega))) (hbound 2 (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- The quartic increment rate and ratio disc supply the chart guards.
At every fixed stop, the fixed plane comparison gives small native
activity through the period-dependent depth used by the Ward shell. -/
theorem selectedWardPointShell_of_fixedPlane_and_quarticRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ∃ κ₀ ε : ℝ, 0 < κ₀ ∧ 0 < ε ∧ Real.sqrt 1000*ε ≤ 1/64 ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ δ > 0, ∀ i,
        let D := packet7C3SelectedChart P i
        ∀ g : ℝ, (g : ℂ) ∈ Metric.ball (0 : ℂ) δ →
          ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop,
            letI : Fact (0 < (packet7InitialRadius D/2)*L.val) :=
              ⟨mul_pos (packet7C3PositionScale_pos D) (zero_lt_one.trans_le L.property)⟩
            PointShellDecay D g L.val κ ε H := by
  classical
  obtain ⟨θ, κP, ρP, ε, dP, hθ, hκP, hρP, hε, hdP, hεsmall, Hpoint⟩ :=
    selectedWardPointShell_of_ordinaryTrackMass P
  by_cases hIndex : Nonempty (W.weights × DressedSourceParameter s.val b)
  swap
  · refine ⟨κP, ε, hκP, hε, hεsmall, fun _ _ _ => ⟨dP,hdP,?_⟩⟩
    exact fun i => (hIndex ⟨i⟩).elim
  let i₀ := Classical.choice hIndex
  let D₀ := packet7C3SelectedChart P i₀
  let lo := s.val/(4*(1+b*s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  obtain ⟨dV, hdV, Hvac⟩ := packet8WardRetainedZero_vacuum_ne_zero_on_compact
    D₀ (packet7C3SelectedChart_profile P i₀) ((packet7C3Parameters D₀).toWard 0)
    (hi := 1/2) hlo (pow_pos s.property 2) ε hε hεsmall
  obtain ⟨Γ, κA, hΓ, hκA, Hact⟩ := selectedWardSignedPlane_prefixMass_of_matchedSeed P
  obtain ⟨κS, hκS, Hplane⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits P
  let ηmax := min κA κS/2
  have hηmax : 0 < ηmax := half_pos (lt_min hκA hκS)
  obtain ⟨ρ₀, η, κW, hρ₀, hη, hηcap, hκW, Hwind⟩ :=
    selectedWardOrdinaryTrack_prefixMass_of_fixedPlane_of_reserve_cap P ηmax hηmax
  let Ctrim := 1 + 4*((6 : ℕ).factorial : ℝ)/(η/2)^6*Real.exp (4*η) +
    4*((8 : ℕ).factorial : ℝ)/(η/2)^8*Real.exp (4*η)
  let ρ := max (max 1 ρP) (max (max ρ₀ (20*√Γ)) (√(2048*Γ*Ctrim)))
  have hρ₁ : 1 ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hρw : ρ₀ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hρp : ρP ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρa : 20*√Γ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hρsq : 2048*Γ*Ctrim ≤ ρ^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 2048*Γ*Ctrim by unfold Ctrim; positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) _
  obtain ⟨ds, C, _, hds, hC, Hplane⟩ := Hplane ρ hρ₁
  obtain ⟨κD, hκD, dD, hdD, J, hJ, w, hw, Hseed⟩ :=
    selectedWardFixedPlane_centeredSeed P ρ hρ₁
  obtain ⟨dQ, hdQ, Q, hQ, HQ⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hRate
  let cap := min (min η κD) (min κP κW)
  have hcap : 0 < cap := lt_min (lt_min hη hκD) (lt_min hκP hκW)
  refine ⟨cap, ε, hcap, hε, hεsmall, ?_⟩
  intro κ hκ hk
  have hkη : κ ≤ η := hk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκη : κ+η ≤ min κA κS := by
    unfold ηmax at hηcap
    linarith
  have htrim : 512*Γ/ρ^2 * nativePositionPlaneTrimConstant (κ+η) ≤ 1/4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    have hb := fixedPlaneTrimCost_le η (κ+η) hη (by linarith) (by linarith)
    change nativePositionPlaneTrimConstant (κ+η) ≤ Ctrim at hb
    nlinarith only [hρsq, mul_le_mul_of_nonneg_left hb (show 0 ≤ 512*Γ by positivity)]
  obtain ⟨B, da, hB, hda, Hact⟩ := Hact κ η ρ Q C hκ hη.le (hκη.trans (min_le_left _ _))
    hρa htrim hQ hC.le
  obtain ⟨dw, hdw, Hwind⟩ := Hwind κ ρ B J θ w hκ
    (hk.trans ((min_le_right _ _).trans (min_le_right _ _))) hρw hB.le hJ.le hθ hw
  let d := min (min dD ds) (min (min da dw) (min (min dQ dᵣ) (min dV dP)))
  have hd : 0 < d := lt_min (lt_min hdD hds) (lt_min (lt_min hda hdw) (lt_min (lt_min hdQ hdᵣ) (lt_min hdV hdP)))
  refine ⟨d, hd, ?_⟩
  intro i D g hg H
  have hg' : ‖(g : ℂ)‖ < d := mem_ball_zero_iff.mp hg
  have hgs : ‖(g : ℂ)‖ < ds := hg'.trans_le (by unfold d; simp)
  have hgD : ‖(g : ℂ)‖ < dD := hg'.trans_le (by unfold d; simp)
  have hga : ‖(g : ℂ)‖ < da := hg'.trans_le (by unfold d; simp)
  have hgw : ‖(g : ℂ)‖ < dw := hg'.trans_le (by unfold d; simp)
  have hgQ : ‖(g : ℂ)‖ < dQ := hg'.trans_le (by unfold d; simp)
  have hgr : ‖(g : ℂ)‖ < dᵣ := hg'.trans_le (by unfold d; simp)
  have hgv : ‖(g : ℂ)‖ < dV := hg'.trans_le (by unfold d; simp)
  have hgp : ‖(g : ℂ)‖ < dP := hg'.trans_le (by unfold d; simp)
  let c := packet7InitialRadius D
  let t := c/2
  let base := nativePositionOrdinaryTrackSeedLabels
  have ht : 0 < t := packet7C3PositionScale_pos D
  have hc : 0 < c := by unfold t at ht; linarith
  have hWidth := packet7C3SelectedChart_gaussianWidth_mem_compact P i
  have hc₁ : c ≤ 1 := by
    have hh : t ≤ 1/2 := hWidth.2.2
    unfold t at hh
    linarith
  obtain ⟨u, v, hv, hn, hseed⟩ := Hseed κ hκ.le (hk.trans ((min_le_left _ _).trans (min_le_right _ _)))
    i (g : ℂ) hgD
  obtain ⟨_, _, _, _, _, v₀, hv₀, _, _, _, _, _, hmass⟩ := Hplane i (g : ℂ) hgs
  have hmass' : nativeJetPlaneFamilyMass (base.2.degree 0) (κ+η) ρ 1 1 (base.2.directions 0) (v 0) ≤
      ENNReal.ofReal (C*‖(g : ℂ)‖) := by
    have hEq : v 0 = v₀ := hv.trans hv₀.1.symm
    rw [hEq]
    refine (nativeJetPlaneFamilyMass_mono_spatial (base.2.degree 0)
      (fun l => ⟨.inl ⟨0, base.2.positive 0 l⟩⟩) (hκη.trans (min_le_right _ _))
      ρ 1 1 (base.2.directions 0) v₀).trans ?_
    simpa only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
      using! hmass.2
  have hLg : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ t*L := by
    filter_upwards [eventually_ge_atTop (max 1 (1/t))] with L hL
    exact ⟨(le_max_left _ _).trans hL, ((div_le_iff₀ ht).mp ((le_max_right _ _).trans hL)).trans_eq (mul_comm _ _)⟩
  have hRows : ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < t*L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let mask := nativeReceivingLowModeProjection c L 0
      (∀ X, read (mask X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
        (read (mask (nativePositionTorusTrackTarget D (g : ℂ) 1 0 0 L 0))) := by
    filter_upwards [hLg] with L hL
    exact fun hT => (hseed L (zero_lt_one.trans_le hL.1) hL.1 hL.2).1
  have hCmp : Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (t*L) κ ρ 1 1
      (base.2.directions 0) (u L 0-v 0)) atTop (𝓝 0) := by
    have hL := (Real.tendsto_exp_atBot.comp
      (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hw))).const_mul (J*‖(g : ℂ)‖)
    have he : Tendsto (fun L : ℝ => ENNReal.ofReal (J*‖(g : ℂ)‖*Real.exp (-w*√L))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hL
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => zero_le)
      (hLg.mono fun L hL => (hseed L (zero_lt_one.trans_le hL.1) hL.1 hL.2).2.2)
  have hz := hRatio i (g : ℂ) hgr
  have hPlane := Hact i (g : ℂ) hga u v hz (HQ i _ hgQ).2.2 hn hmass' hRows hCmp
  filter_upwards [eventually_large_for_fixed_stop c hc H (max 1 lo⁻¹)] with L hLarge
  letI : Fact (0 < t*L.val) := ⟨mul_pos ht (zero_lt_one.trans_le L.property)⟩
  obtain ⟨N, hHN, hLow, hHigh, hActive⟩ := ward_horizon_at_volume_with_active_prefix c L.val hc hc₁ H hLarge.2.2
  have hs := hseed L.val (zero_lt_one.trans_le L.property) L.property hLarge.2.1
  have hvac := (Hvac D (packet7C3SelectedChart_profile P i) hWidth.2
    (packet7W4_selectedChart_discriminant_ge P i) L.val hLarge.1).2.2 _ (mem_ball_zero_iff.mpr hgv)
  have hMass := Hwind i (g : ℂ) L.val N hLow.le hActive hgw (fun j _ => hz j) u v
    (hPlane N) (by simpa only [nativePositionTrackLabels, nativePositionTorusTrack,
      nativeJetRecursiveTrack, Nat.rec_zero, wardOrdinarySignedPlaneTrack, pow_zero, inv_one] using! hs.2.2)
  refine Hpoint κ hκ (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) i g L.val
    (zero_lt_one.trans_le L.property) H N hHN.le hLarge.2.1 hgp hHigh hActive
    (fun j _ => hz j) hs.2.1 hvac u ?_ ?_
  · simpa only [nativePositionTorusTrack, nativeJetRecursiveTrack, Nat.rec_zero] using! hs.1
  · intro j hj
    refine le_trans (mul_le_mul' le_rfl ?_) (hMass j hj)
    have hR : 0 < ((2 : ℝ)^j)⁻¹ := inv_pos.mpr (by positivity)
    exact nativeJetFamilyMassAt_mono_degreeWeight _ _ _ _ _ _ _ hρP.le hρp hR.le _ _

end TiltedIsing.Impl.RG.Weak51.WardMerger
