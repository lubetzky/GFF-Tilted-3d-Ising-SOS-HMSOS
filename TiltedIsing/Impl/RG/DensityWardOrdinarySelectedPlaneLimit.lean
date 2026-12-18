-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardOrdinaryPrefixDefect
public import TiltedIsing.Impl.RG.WardFixedPlaneCenteredSeed
import all TiltedIsing.Impl.RG.WardPointShellFromFixedPlane
import TiltedIsing.Impl.RG.WardFixedPlaneActivity
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
import TiltedIsing.Impl.Reference.PositionOrdinaryUniformMaskedRows
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The matched centered seed gives a single signed ordinary plane track
on a selected complex disc. The same torus track gives the masked receiving
rows and converges to the plane track at every fixed shell. -/
theorem selectedWardOrdinaryTrack_volumeLimit_from_centeredSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρMin e : ℝ) (he : 0 < e) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ d ρ η B : ℝ, 0 < d ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < η ∧ 0 < B ∧
      ∀ i,
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let base := nativePositionOrdinaryTrackSeedLabels
        ∃ (u : ℂ → ℝ → NativePositionWords base.2) (v : ℂ → NativePositionWords base.2),
          SelectedOrdinaryUniformReceivingRows D d κ ρ e u ∧
          ∀ g, ‖g‖ < d → ∀ j,
            let labels := (nativePositionTrackLabels base j).2
            let R := ((2 : ℝ)^j)⁻¹
            let U L := nativePositionTorusTrack base D g 0 (u g) j L
            let V := wardOrdinarySignedPlaneTrack base D g (v g) j
            nativeJetPlaneFamilyMass (labels.degree 0) (κ+η) ρ R R (labels.directions 0) (V 0) ≤
              ENNReal.ofReal (B*‖g‖) ∧
            Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (t*L) κ ρ R R
              (labels.directions 0) (U L 0 - V 0)) atTop (𝓝 0) := by
  classical
  obtain ⟨θR, ΓR, κR, dR, hθR, _, hκR, hdR, hReceive⟩ :=
    selectedPositionOrdinaryTrack_uniformRows_of_uniformMass P
  obtain ⟨Γ, κA, hΓ, hκA, Hact⟩ := selectedWardSignedPlane_prefixMass_of_matchedSeed P
  obtain ⟨κS, hκS, Hplane⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits P
  let ηmax := min κA κS/2
  have hηmax : 0 < ηmax := half_pos (lt_min hκA hκS)
  obtain ⟨ρ₀, η, κW, _, hη, hηcap, hκW, Hwind⟩ :=
    selectedWardOrdinaryTrack_prefixDefect_of_fixedPlane P ηmax hηmax
  let Ctrim := 1 + 4*((6 : ℕ).factorial : ℝ)/(η/2)^6*Real.exp (4*η) +
    4*((8 : ℕ).factorial : ℝ)/(η/2)^8*Real.exp (4*η)
  let ρ := max (max 1 ρMin) (max (max ρ₀ (20*√Γ)) (max (√(2048*Γ*Ctrim)) (20*√ΓR)))
  have hρ₁ : 1 ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hρw : ρ₀ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hρp : ρMin ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρa : 20*√Γ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hρR : 20*√ΓR ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρsq : 2048*Γ*Ctrim ≤ ρ^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 2048*Γ*Ctrim by unfold Ctrim; positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _
  obtain ⟨ds, C, _, hds, hC, Hplane⟩ := Hplane ρ hρ₁
  obtain ⟨κD, hκD, dD, hdD, J, hJ, w, hw, Hseed⟩ :=
    selectedWardFixedPlane_centeredSeed P ρ hρ₁
  obtain ⟨dQ, hdQ, Q, hQ, HQ⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hRate
  let cap := min (min η κD) (min κW κR)
  have hcap : 0 < cap := lt_min (lt_min hη hκD) (lt_min hκW hκR)
  refine ⟨cap, hcap, ?_⟩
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
  obtain ⟨dw, K, w', hdw, hK, hw', Hwind⟩ := Hwind κ ρ B J w hκ
    (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) hρw hB.le hJ.le hw
  let β := min e (1 / (2*θR))
  have hβ : 0 < β := lt_min he (by positivity)
  let d := min (min dD ds) (min (min da dw) (min (min dQ dᵣ) (min dR (β/(1+B+K)))))
  have hd : 0 < d :=
    lt_min (lt_min hdD hds) (lt_min (lt_min hda hdw)
      (lt_min (lt_min hdQ hdᵣ) (lt_min hdR (div_pos hβ (by positivity)))))
  refine ⟨d, ρ, η, B, hd, hρ, hρp, hη, hB, ?_⟩
  intro i D c t base
  have ht : 0 < t := packet7C3PositionScale_pos D
  let labels (j : ℕ) := (nativePositionTrackLabels base j).2
  let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
  let U (g : ℂ) (u : ℝ → NativePositionWords base.2) j L := nativePositionTorusTrack base D g 0 u j L
  let V (g : ℂ) (v : NativePositionWords base.2) j := wardOrdinarySignedPlaneTrack base D g v j
  let M (j : ℕ) (L : ℝ) := nativeJetFamilyMassAt (m := 0) ((labels j).degree 0) (t*L) κ ρ (R j) (R j)
    ((labels j).directions 0)
  let Seed (g : ℂ) (u : ℝ → NativePositionWords base.2) :=
    ∀ (L : ℝ), 1 ≤ L → 1 ≤ t*L → ∀ (hT : 0 < t*L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let mask := nativeReceivingLowModeProjection c L 0
      (∀ X, read (mask X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
        (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))
  have hLg : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ t*L := by
    filter_upwards [eventually_ge_atTop (max 1 (1/t))] with L hL
    exact ⟨(le_max_left _ _).trans hL, ((div_le_iff₀ ht).mp ((le_max_right _ _).trans hL)).trans_eq (mul_comm _ _)⟩
  have hGuard (g : ℂ) (hg : ‖g‖ < d) := hRatio i g (hg.trans_le (by unfold d; simp))
  have hMatched (g : {g : ℂ // ‖g‖ < d}) :
      ∃ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
        Seed g.val u ∧
        (∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
          ((labels j).directions 0) (V g.val v j 0) ≤ ENNReal.ofReal (B*‖g.val‖)) ∧
        ∀ j L, 1 ≤ L → 1 ≤ t*L → Real.pi/(4*c) ≤ L/(2 : ℝ)^j →
          (∀ k < j, 1 ≤ R k * L) →
          M j L (U g.val u j L 0 - V g.val v j 0) ≤
            ENNReal.ofReal (K*‖g.val‖*Real.exp (-w'*Real.sqrt (L/(2 : ℝ)^j))) := by
    have hg := g.property
    let z := g.val
    have hgs : ‖z‖ < ds := hg.trans_le (by unfold d; simp)
    have hgD : ‖z‖ < dD := hg.trans_le (by unfold d; simp)
    have hga : ‖z‖ < da := hg.trans_le (by unfold d; simp)
    have hgw : ‖z‖ < dw := hg.trans_le (by unfold d; simp)
    have hgQ : ‖z‖ < dQ := hg.trans_le (by unfold d; simp)
    obtain ⟨u, v, hv, hn, hseed⟩ := Hseed κ hκ.le (hk.trans ((min_le_left _ _).trans (min_le_right _ _)))
      i z hgD
    obtain ⟨_, _, _, _, _, v₀, hv₀, _, _, _, _, _, hmass⟩ := Hplane i z hgs
    have hmass' : nativeJetPlaneFamilyMass (base.2.degree 0) (κ+η) ρ 1 1 (base.2.directions 0) (v 0) ≤
        ENNReal.ofReal (C*‖z‖) := by
      have hEq : v 0 = v₀ := hv.trans hv₀.1.symm
      rw [hEq]
      refine (nativeJetPlaneFamilyMass_mono_spatial (base.2.degree 0)
        (fun l => ⟨.inl ⟨0, base.2.positive 0 l⟩⟩) (hκη.trans (min_le_right _ _))
        ρ 1 1 (base.2.directions 0) v₀).trans ?_
      simpa only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
        using! hmass.2
    have hRows : ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < t*L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
          (read (mask (nativePositionTorusTrackTarget D z 1 0 0 L 0))) := by
      filter_upwards [hLg] with L hL
      exact fun hT => (hseed L (zero_lt_one.trans_le hL.1) hL.1 hL.2).1
    have hCmp : Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (t*L) κ ρ 1 1
        (base.2.directions 0) (u L 0-v 0)) atTop (𝓝 0) := by
      have hL := (Real.tendsto_exp_atBot.comp
        (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hw))).const_mul (J*‖z‖)
      have he : Tendsto (fun L : ℝ => ENNReal.ofReal (J*‖z‖*Real.exp (-w*√L))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hL
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
        (Eventually.of_forall fun _ => zero_le)
        (hLg.mono fun L hL => (hseed L (zero_lt_one.trans_le hL.1) hL.1 hL.2).2.2)
    have hz := hGuard z hg
    have hPlane := Hact i z hga u v hz (HQ i _ hgQ).2.2 hn hmass' hRows hCmp
    refine ⟨u, v, fun L hL hSide _ => (hseed L (zero_lt_one.trans_le hL) hL hSide).1,
      fun j => hPlane j j le_rfl, ?_⟩
    intro j L hL hSide hVol hAct
    have hs := (hseed L (zero_lt_one.trans_le hL) hL hSide).2.2
    exact Hwind i z L j hVol hAct hgw (fun k _ => hz k) u v (hPlane j)
      (by simpa only [nativePositionTrackLabels, nativePositionTorusTrack, nativeJetRecursiveTrack,
        Nat.rec_zero, wardOrdinarySignedPlaneTrack, pow_zero, inv_one] using! hs) j le_rfl
  choose u v hSeed hPlane hDefect using hMatched
  let u' (g : ℂ) := if hg : ‖g‖ < d then u ⟨g,hg⟩ else 0
  let v' (g : ℂ) := if hg : ‖g‖ < d then v ⟨g,hg⟩ else 0
  have hPeriod (j : ℕ) : Tendsto (fun L : ℝ => L/(2 : ℝ)^j) atTop atTop := by
    have h : 0 < R j := by dsimp [R]; positivity
    simpa only [id_eq, R, div_eq_mul_inv, mul_comm] using
      ((tendsto_const_mul_atTop_of_pos h).mpr (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  have hLarge (j : ℕ) : ∀ᶠ L : ℝ in atTop,
      (1 ≤ L ∧ 1 ≤ t*L) ∧ Real.pi/(4*c) ≤ L/(2 : ℝ)^j ∧ (∀ k < j, 1 ≤ R k * L) := by
    have h := (eventually_all_finset (Finset.range j)).mpr fun k _ =>
      ((tendsto_const_mul_atTop_of_pos (show 0 < R k by dsimp [R]; positivity)).mpr
        tendsto_id).eventually_ge_atTop 1
    exact hLg.and (((hPeriod j).eventually_ge_atTop (Real.pi/(4*c))).and
      (by simpa only [Finset.mem_range, id_eq] using h))
  have hMass (j : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
      M j L (U g (u' g) j L 0) ≤ ENNReal.ofReal β := by
    filter_upwards [hLarge j] with L hL g hg
    have hg' := mem_ball_zero_iff.mp hg
    let x : {g : ℂ // ‖g‖ < d} := ⟨g,hg'⟩
    have hR : 0 < R j := by dsimp [R]; positivity
    let : Fact (0 < R j*(t*L)) := ⟨mul_pos hR (zero_lt_one.trans_le hL.1.2)⟩
    rw [show u' g = u x from dite_eq_left hg']
    have hDef := hDefect x j L hL.1.1 hL.1.2 hL.2.1 hL.2.2
    have hTorus := nativeJetFamilyMassAt_le_plane ((labels j).degree 0)
      (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩)
      (t*L) κ ρ (R j) (R j) hκ.le ((labels j).directions 0) (V g (v x) j 0)
    have hPlane' : M j L (V g (v x) j 0) ≤ ENNReal.ofReal (B*‖g‖) := by
      refine hTorus.trans ((nativeJetPlaneFamilyMass_mono_spatial ((labels j).degree 0)
        (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩) (le_add_of_nonneg_right hη.le)
        ρ (R j) (R j) ((labels j).directions 0) (V g (v x) j 0)).trans (hPlane x j))
    have hTri := nativeJetFamilyMass_sub_le ((labels j).degree 0) (t*L) κ ρ (R j) (R j)
      ((labels j).directions 0) (U g (u x) j L 0) (V g (v x) j 0) 0
    have hSum : M j L (U g (u x) j L 0) ≤
        M j L (U g (u x) j L 0 - V g (v x) j 0) + M j L (V g (v x) j 0) := by
      simpa only [M, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*(t*L)),
        Pi.sub_def, Pi.zero_apply, sub_zero] using hTri
    have hExp : Real.exp (-w'*Real.sqrt (L/(2 : ℝ)^j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw'.le) (Real.sqrt_nonneg _))
    have hSmall : (K+B)*‖g‖ ≤ β := by
      have h := (lt_div_iff₀ (by positivity : 0 < 1+B+K)).mp
        (hg'.trans_le (show d ≤ β/(1+B+K) by unfold d; simp))
      nlinarith only [h, norm_nonneg g]
    refine hSum.trans ((add_le_add hDef hPlane').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ K*‖g‖*1 + B*‖g‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hExp (mul_nonneg hK (norm_nonneg g))) le_rfl
        _ = (K+B)*‖g‖ := by ring
        _ ≤ β := hSmall)
  have hRead := hReceive i base u' d κ ρ (by unfold d; simp) hκ
    (hk.trans ((min_le_right _ _).trans (min_le_right _ _))) hρR (fun _ _ _ => Nat.zero_le _)
    (fun j g hg => (hGuard g (mem_ball_zero_iff.mp hg) j).trans (by norm_num))
    (hLg.mono fun L hL g hg => by
      have hg' := mem_ball_zero_iff.mp hg
      have h := hSeed ⟨g,hg'⟩ L hL.1 hL.2
      simpa only [u', dite_eq_left hg', nativePositionTorusTrack, nativeJetRecursiveTrack, Nat.rec_zero,
        nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add] using! h)
    (fun j => (hMass j).mono fun L hL g hg => by
      refine (mul_le_mul' le_rfl (hL g hg)).trans ?_
      rw [← ENNReal.ofReal_mul hθR.le]
      have hh := mul_le_mul_of_nonneg_left (min_le_right e (1/(2*θR))) hθR.le
      have hh' : θR * (1/(2*θR)) = 1/2 := by field_simp
      rw [hh'] at hh
      rw [← show ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num]
      exact ENNReal.ofReal_le_ofReal hh)
  refine ⟨u', v', ?_, ?_⟩
  · intro j
    filter_upwards [hMass j, hRead j] with L hM hL g hg
    refine ⟨(hM g hg).trans (ENNReal.ofReal_le_ofReal (min_le_left ..)), ?_⟩
    simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add] using (hL g hg).1
  · intro g hg j
    let x : {g : ℂ // ‖g‖ < d} := ⟨g,hg⟩
    rw [show u' g = u x from dite_eq_left hg, show v' g = v x from dite_eq_left hg]
    refine ⟨hPlane x j, ?_⟩
    have hDecay := (Real.tendsto_exp_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp (hPeriod j)).const_mul_atTop_of_neg (neg_neg_of_pos hw'))).const_mul (K*‖g‖)
    have hZero : Tendsto (fun L : ℝ => ENNReal.ofReal
        (K*‖g‖*Real.exp (-w'*Real.sqrt (L/(2 : ℝ)^j)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hDecay
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
      (Eventually.of_forall fun _ => bot_le)
      ((hLarge j).mono fun L hL => hDefect x j L hL.1.1 hL.1.2 hL.2.1 hL.2.2)

end TiltedIsing.Impl.RG.Weak51.WardMerger
