-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticPositiveDepthAssembly
public import TiltedIsing.Impl.Reference.PositionEndpointWeights
public import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingPrefix
public import TiltedIsing.Impl.Reference.PositionOrdinarySeedSpatialReserve
public import TiltedIsing.Impl.Reference.PositionPlanePrefixMass
public import TiltedIsing.Impl.Reference.SelectedScalarEndpoint
import all TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.PositionMatchedKineticBounds
import TiltedIsing.Impl.Reference.PositionForcingDisc
import TiltedIsing.Impl.Reference.SelectedScalarEndpoint
import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingPrefix
import TiltedIsing.Impl.Reference.PositionPlanePrefixMass
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.PositionEndpointWeights
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.PositionOrdinaryUniformSeed
import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedContacts
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The native scalar comparison with the matched contact identification -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeJetFamilyMassAt_mono_spatial
    {I : Type*} {m : ℕ} (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (T : ℝ) {κ κ' : ℝ} (hκ : κ ≤ κ') (ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (A : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMassAt f T κ ρ s r dirs A ≤ nativeJetFamilyMassAt f T κ' ρ s r dirs A := by
  by_cases hp : 0 < r*T
  · let : Fact (0 < r*T) := ⟨hp⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left hp]
    apply ENNReal.tsum_le_tsum
    intro l
    let := hSlots l
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (r*T) hκ (r • x)
  · simp only [nativeJetFamilyMassAt, dite_eq_right hp, le_refl]

private theorem nativePosition_forcingWeights_choice (Γ κ κS : ℝ) (hΓ : 1 ≤ Γ) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ 20*Real.sqrt Γ ≤ ρ ∧
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 ∧
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κS ≤ 1/4 ∧
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 := by
  obtain ⟨ρP, hρP, hρPG, hTrimP, _⟩ := nativePosition_endpointWeight_choice Γ κ
  obtain ⟨ρS, hρS, _, _, hTrimS⟩ := nativePosition_endpointWeight_choice Γ κS
  let cT := nativePositionTorusTrimCost κ
  have hcT : 0 ≤ cT := by dsimp [cT, nativePositionTorusTrimCost]; positivity
  let ρT := Real.sqrt (12800*Γ*cT)
  let ρ := max ρP (max ρS ρT)
  have hρP' : ρP ≤ ρ := le_max_left ..
  have hρS' : ρS ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hρT' : ρT ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  have hρ : 0 < ρ := hρP.trans_le hρP'
  have hρ1 : 1 ≤ ρ := by
    have ht := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at ht
    linarith [hρPG.trans hρP']
  have hSmallP : ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrimP
    gcongr <;> exact nativePositionPlaneTrimConstant_nonneg κ
  have hSmallS : 512*Γ/ρ^2 * nativePositionPlaneTrimConstant κS ≤ 1/4 := by
    refine le_trans ?_ hTrimS
    gcongr <;> exact nativePositionPlaneTrimConstant_nonneg κS
  have hSmallT : ENNReal.ofReal (512*Γ/ρ^2*cT) ≤ 1/25 := by
    have hsq : 12800*Γ*cT ≤ ρ^2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 12800*Γ*cT by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρT' _
    have h : 512*Γ/ρ^2*cT ≤ 1/25 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
      linarith
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal h
  exact ⟨ρ, hρ1, hρPG.trans hρP', hSmallP, hSmallS, hSmallT⟩

private theorem selectedNativeAllDepthComparison_of_neutralSeed
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      let D := packet7C3SelectedChart P
      let c i := packet7InitialRadius (D i)
      (hR0 : Packet7R0QuarticIncrementRate D) →
      ∃ (d κ ρ : ℝ), 0 < d ∧ 0 < κ ∧ 0 < ρ ∧
      let base := nativePositionOrdinaryTrackSeedLabels
      ∃ (u : W.weights × DressedSourceParameter s.val b → ball (0 : ℂ) d → ℝ → NativePositionWords base.2)
        (v : W.weights × DressedSourceParameter s.val b → ball (0 : ℂ) d → NativePositionWords base.2),
      (∀ i, ∀ᶠ L in atTop, ∀ g : ball (0 : ℂ) d, ∀ (hT : 0 < c i / 2 * L)
        (read : Alg (irDim (c i) L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection (c i) L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base (D i) 0 L hT 0 (u i g L) l))
          (read (mask (nativePositionTorusTrackTarget (D i) g.val 1 0 0 L 0)))) ∧
      (∀ i g l, PlaneFlavourNeutral (D i) (base.2.colors 0 l) ∨ v i g 0 l = 0) ∧
      ∃ δ A : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < A ∧ (∀ i,
        (∀ g : ℝ, |g| < δ → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 δ)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) δ →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j) ∧
      κ ≤ cap ∧ 20 * Real.sqrt G ≤ ρ ∧
      ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 ∧
      ∃ B > 0, ∀ i (g : ball (0 : ℂ) d) (j : ℕ),
        let T (L : ℝ) := c i / 2 * L
        let U := nativePositionTorusTrack base (D i) g.val 0 (u i g)
        let Y := nativePositionPlaneTrack base (D i) g.val 1 0 (v i g)
        let labels := (nativePositionTrackLabels base j).2
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio (D i) g.val j‖ ≤ 1/201 ∧
        (∀ᶠ L in atTop, ∀ k < j+1, nativeReceivingVacuum (D i) g.val L k ≠ 0) ∧
        (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim (c i) L) →ₗ[ℂ] ℂ),
          let mask := nativeReceivingLowModeProjection (c i) L j
          (∀ X, read (mask X) = read X) →
          HasSum (fun l => read (nativePositionTorusTrackRow base (D i) j L hT 0 (U j L) l))
            (read (mask (nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0)))) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
          (labels.directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) ∧
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
          (labels.directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g.val‖) := by
  obtain ⟨Se, hSe, hEndpoint⟩ := selectedPositionTorusRun_scalarEndpoint_le_of_prefixComparison support hsupport
  obtain ⟨Sa, hSa, hAll⟩ :=
    selectedNativeAllDepthComparison_of_scalarEndpoint_and_uniformPositiveDepthBounds support hsupport
  refine ⟨min Se Sa, lt_min hSe hSa, ?_⟩
  intro W b s P hs G cap hcap D c hR0
  obtain ⟨Γe, κe, hΓe, hκe, hEnd⟩ := hEndpoint P (hs.trans (min_le_left ..))
  obtain ⟨θp, Γp, Np, κp, dp, hθp, hΓp, hNp, hκp, hdp, hPoint⟩ :=
    selectedPositionOrdinaryTrack_prefix_of_seed_mass_and_contacts P
  obtain ⟨Γb, κb, hΓb, hκb, hPlaneMass⟩ := selectedPositionPlaneTracks_mass_le_of_seed_and_guardsThrough P
  obtain ⟨θm, Γm, κm, hθm, hΓm, hκm, hMarked⟩ :=
    selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity P
  obtain ⟨θf, Γf, κf, hθf, hΓf, hκf, hForce⟩ :=
    selectedPositionOrdinaryTrack_forcing_uniform_of_seedNet P
  obtain ⟨θk, Γk, κk, dk, hθk, hΓk, hκk, hdk, hKinetic⟩ :=
    selectedPositionKinetic_bounds_and_vacua_of_matched_forcing P
  obtain ⟨θa, Γa, κa, da, hθa, hΓa, hκa, hda, hContact⟩ :=
    selectedPositionOrdinaryTrack_contacts_of_neutralComparison P
  obtain ⟨κn, hκn, hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed P
  let S := selectedPositionOrdinaryTrackSeed_uniformComparison_neutral P
  let Γ := max Γe (max Γp (max Γb (max Γm (max Γf (max Γk (max Γa G))))))
  have hGe : Γe ≤ Γ := le_max_left ..
  have hGp : Γp ≤ Γ := (le_max_left ..).trans (le_max_right ..)
  have hGb : Γb ≤ Γ := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hGm : Γm ≤ Γ := (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans (le_max_right ..)
  have hGf : Γf ≤ Γ := ((((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans (le_max_right ..)).trans (le_max_right ..)
  have hGk : Γk ≤ Γ := by dsimp [Γ]; simp
  have hGa : Γa ≤ Γ := by dsimp [Γ]; simp
  have hGreq : G ≤ Γ := by dsimp [Γ]; simp
  let θ := max θp (max θm (max θf (max θk θa)))
  have hTp : θp ≤ θ := le_max_left ..
  have hTm : θm ≤ θ := (le_max_left ..).trans (le_max_right ..)
  have hTf : θf ≤ θ := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hTk : θk ≤ θ := by dsimp [θ]; simp
  have hTa : θa ≤ θ := by dsimp [θ]; simp
  let κS := min S.choose (min κb (min κm κf))
  have hS0 : κS ≤ S.choose := min_le_left ..
  have hSb : κS ≤ κb := (min_le_right ..).trans (min_le_left ..)
  have hSm : κS ≤ κm := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hSf : κS ≤ κf := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..)))
  let κ := min (κS/2) (min κe (min κp (min κk (min κa (min κn cap)))))
  have hW0 : κ ≤ κS/2 := min_le_left ..
  have hWe : κ ≤ κe := (min_le_right ..).trans (min_le_left ..)
  have hWp : κ ≤ κp := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hWk : κ ≤ κk := by dsimp [κ]; simp
  have hWa : κ ≤ κa := by dsimp [κ]; simp
  have hWn : κ ≤ κn := by dsimp [κ]; simp
  have hθ : 0 < θ := hθp.trans_le hTp
  have hΓ : 1 ≤ Γ := hΓe.trans hGe
  have hκS : 0 < κS := lt_min S.choose_spec.1 (lt_min hκb (lt_min hκm hκf))
  have hκ : 0 < κ := lt_min (half_pos hκS) (lt_min hκe (lt_min hκp (lt_min hκk (lt_min hκa (lt_min hκn hcap)))))
  have hκlt : κ < κS := hW0.trans_lt (half_lt_self hκS)
  obtain ⟨ρ, hρ1, hρΓ, hTrimP, hTrimS, hTrimT⟩ := nativePosition_forcingWeights_choice Γ κ κS hΓ
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  let cT := nativePositionTorusTrimCost κ
  have hcT : 0 ≤ cT := by dsimp [cT, nativePositionTorusTrimCost]; positivity
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hSmallP : ENNReal.ofReal (512*Γe/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrimP
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGe (by norm_num)) (sq_nonneg ρ)) (nativePositionPlaneTrimConstant_nonneg κ)
  have hSmallS : 512*Γb/ρ^2 * nativePositionPlaneTrimConstant κS ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGb (by norm_num)) (sq_nonneg ρ)) (nativePositionPlaneTrimConstant_nonneg κS)).trans hTrimS
  have hSmallT : ENNReal.ofReal (512*Γk/ρ^2*cT) ≤ 1/25 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGk (by norm_num)) (sq_nonneg ρ)) hcT)).trans hTrimT
  obtain ⟨dq, hdq, Q, hQ, hQuartic⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hR0
  obtain ⟨di, Bi, hdi, hBi, hInc⟩ := hR0
  obtain ⟨du, Hu, hdu, hHu, hUV⟩ := selectedNativeUV_kinetic_le P
  let Q' := max Q Bi
  have hQ' : 0 ≤ Q' := hQ.trans (le_max_left ..)
  let H := S.choose_spec.2 ρ hρ1
  let ds := H.choose
  let C := H.choose_spec.choose
  have hds : 0 < ds := H.choose_spec.choose_spec.1
  have hC : 0 < C := H.choose_spec.choose_spec.2.1
  obtain ⟨B, db, hB, hdb, hPlaneMass⟩ := hPlaneMass κS hκS hSb ρ hρ
    (by have := hWeight Γb hGb; linarith [Real.sqrt_nonneg Γb]) hSmallS Q' C hQ' hC.le
  obtain ⟨de, F, H₁, hde, hF, hH₁, hEnd⟩ := hEnd κ hκ hWe ρ (hWeight Γe hGe) hSmallP Q' B hQ' hB
  let d₀ := min dp (min db (min ds (min dq (min di (min du (min de (min dk da)))))))
  have hd₀ : 0 < d₀ := lt_min hdp (lt_min hdb (lt_min hds (lt_min hdq (lt_min hdi (lt_min hdu (lt_min hde (lt_min hdk hda)))))))
  let activityCap := min (1/(8*θp)) (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72 * (Np + 8 * θp + 1))))
  have hActivityCap : 0 < activityCap := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨d, a, hd, hd₀', ha, hBa, hacap, haθ, haTri, haConn⟩ :=
    nativePosition_forcingDisc_choice B θ cT d₀ activityCap hB.le hθ hcT hd₀ hActivityCap
  have hdp' : d ≤ dp := hd₀'.le.trans (min_le_left ..)
  have hdb' : d ≤ db := hd₀'.le.trans ((min_le_right ..).trans (min_le_left ..))
  have hds' : d ≤ ds := hd₀'.le.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hdq' : d ≤ dq := hd₀'.le.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hdi' : d ≤ di := hd₀'.le.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
  have hdu' : d ≤ du := hd₀'.le.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))
  have hde' : d ≤ de := hd₀'.le.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))))
  have hdk' : d ≤ dk := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hda' : d ≤ da := hd₀'.le.trans (by dsimp [d₀]; simp)
  let data i := H.choose_spec.choose_spec.2.2 i κS hκS hS0
  let u i := (data i).choose
  let v i := (data i).choose_spec.choose
  let base := nativePositionOrdinaryTrackSeedLabels
  let labels (j : ℕ) := (nativePositionTrackLabels base j).2
  let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
  let T i (L : ℝ) := c i / 2 * L
  let U i g := nativePositionTorusTrack base (D i) g 0 (u i g)
  let Y i g := nativePositionPlaneTrack base (D i) g 1 0 (v i g)
  let Z i g := nativePositionPlaneTrack base (D i) g 1 0 (nativePositionPlanePureQuarticSeed (D i) g)
  let mass (k : ℝ) (j : ℕ) (m : Fin 2) :=
    nativeJetPlaneFamilyMass (m := m.val) ((labels j).degree m) k ρ (R j) (R j) ((labels j).directions m)
  have hMono j m (A : NativePositionWords (labels j)) : mass κ j m (A m) ≤ mass κS j m (A m) :=
    nativeJetPlaneFamilyMass_mono_spatial ((labels j).degree m)
      (fun l => ⟨.inl ⟨0, (labels j).positive m l⟩⟩) hκlt.le ρ (R j) (R j)
      ((labels j).directions m) (A m)
  have hDirs m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hSide i : ∀ᶠ L in atTop, 1 ≤ T i L :=
    (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos (D i))).eventually_ge_atTop 1
  have hq i g (hg : g ∈ ball (0 : ℂ) d) j :
      ‖packet7C3ComplexQuartic (D i) j g‖ ≤ Q' * ‖g‖ :=
    ((hQuartic i g ((mem_ball_zero_iff.mp hg).trans_le hdq')).2.2 j).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  have hSeedRows i := (hSide i).mono fun L hL g (hg : g ∈ ball (0 : ℂ) d) =>
    (data i).choose_spec.choose_spec.1 L hL g (ball_subset_ball hds' hg)
  refine ⟨d, κ, ρ, hd, hκ, hρ, fun i g => u i g.val, fun i g => v i g.val, ?_, ?_, ?_⟩
  · intro i
    exact (hSeedRows i).mono fun L hL g => hL g.val g.property
  · exact fun i g => (data i).choose_spec.choose_spec.2.2.2.2.2.1 g.val
  have hSeedComp i (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) d,
        nativeJetFamilyMassAt (base.2.degree 0) (T i L) κ ρ 1 1 (base.2.directions 0)
          (u i g L 0 - v i g 0) ≤ ε := by
    as_aux_lemma =>
      filter_upwards [(data i).choose_spec.choose_spec.2.2.2.2.2.2 ε hε] with L hLarge g hg
      refine (nativeJetFamilyMassAt_mono_spatial (base.2.degree 0)
        (fun l => ⟨.inl ⟨0, base.2.positive 0 l⟩⟩) (T i L) hκlt.le ρ 1 1 (base.2.directions 0)
        (u i g L 0 - v i g 0)).trans ?_
      exact hLarge g (ball_subset_ball hds' hg)
  have hPlaneStrong i g (hg : g ∈ ball (0 : ℂ) d) j (hz : ∀ k ≤ j, ‖nativeStepRatio (D i) g k‖ ≤ 1/201) :
      mass κS j 0 (Y i g j 0) + mass κS j 0 (Z i g j 0) ≤ ENNReal.ofReal (B * ‖g‖) :=
    hPlaneMass i g 1 (v i g) j ((mem_ball_zero_iff.mp hg).trans_le hdb') hz (hq i g hg)
      ((data i).choose_spec.choose_spec.2.2.1 g (ball_subset_ball hds' hg))
  have hPlaneSmall i g (hg : g ∈ ball (0 : ℂ) d) j
      (hz : ∀ k ≤ j, ‖nativeStepRatio (D i) g k‖ ≤ 1/201) :
      mass κS j 0 (Y i g j 0) ≤ ENNReal.ofReal a :=
    le_self_add.trans ((hPlaneStrong i g hg j hz).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hB.le).trans hBa)))
  have hContacts (i) (g : ball (0 : ℂ) d) (j : ℕ)
      (hz : ∀ k ≤ j+1, ‖nativeStepRatio (D i) g.val k‖ ≤ 1/201)
      (hRows : _) (hCmp : _)
      (hVac : ∀ᶠ L : ℝ in atTop, ∀ k < j+1, nativeReceivingVacuum (D i) g.val L k ≠ 0) :=
    let hSmallPrefix k (hk : k ≤ j) : mass κ k 0 (Y i g.val k 0) ≤ ENNReal.ofReal a :=
      (hMono k 0 (Y i g.val k)).trans
        (hPlaneSmall i g.val g.property k fun n hn => hz n (hn.trans (hk.trans (Nat.le_succ j))))
    let hNeutralAt := hNeutral i g.val 1 j base (v i g.val) hDirs
      ((data i).choose_spec.choose_spec.2.2.2.2.2.1 g.val)
      hκ.le hWn hρ (fun k hk => (hz k (hk.trans (Nat.le_succ j))).trans (by norm_num))
      (fun k hk => (hSmallPrefix k hk).trans_lt ENNReal.ofReal_lt_top) j le_rfl
    let hActivity : mass κ j 0 (Y i g.val j 0) ≤ ENNReal.ofReal (1/(8*θa)) :=
      (hSmallPrefix j le_rfl).trans (ENNReal.ofReal_le_ofReal (haθ.trans
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hTa (by norm_num)))))
    (hContact i g.val j base (u i g.val) (v i g.val)
      ((mem_ball_zero_iff.mp g.property).trans_le hda') (hz j (Nat.le_succ j)) (hz (j+1) le_rfl)
      κ ρ hκ hWa (hWeight Γa hGa) hDirs hNeutralAt
      hRows (hVac.mono fun _ hL k hk => hL k (hk.trans (Nat.lt_succ_self j))) hCmp hActivity).2
  have hState i (g : ball (0 : ℂ) d) := hPoint i g.val 1 base (u i g.val) (v i g.val) κ ρ
    ((mem_ball_zero_iff.mp g.property).trans_le hdp') hκ hWp (hWeight Γp hGp) hDirs
    ((hSeedRows i).mono fun L hL => hL g.val g.property)
    (ENNReal.tendsto_nhds_zero.mpr fun ε hε => (hSeedComp i ε hε).mono fun L hL => by
      simp only [nativePositionTrackLabels, pow_zero, inv_one, nativePositionTorusTrack, nativeJetRecursiveTrack,
        nativePositionPlaneTrack]
      exact hL g.val g.property)
    (fun j hz => ((hMono j 0 (Y i g.val j)).trans (hPlaneSmall i g.val g.property j hz)).trans
      (ENNReal.ofReal_le_ofReal hacap))
    (fun j hz hRows hCmp hVac => hContacts i g j hz hRows hCmp hVac)
  have hGuard i g (hg : g ∈ ball (0 : ℂ) d) j : ‖nativeStepRatio (D i) g j‖ ≤ 1/201 :=
    (hState i ⟨g,hg⟩ j).1 j le_rfl
  have hPlane i g (hg : g ∈ ball (0 : ℂ) d) j :
      mass κ j 0 (Y i g j 0) ≤ ENNReal.ofReal a :=
    (hMono j 0 (Y i g j)).trans (hPlaneSmall i g hg j fun k _ => hGuard i g hg k)
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hrSub : closedBall (0 : ℂ) r ⊆ ball 0 d := closedBall_subset_ball (half_lt_self hd)
  have hMarkedFin i g (hg : g ∈ closedBall (0 : ℂ) r) j :
      mass κS j 1 (Y i g j 1) < ⊤ := by
    as_aux_lemma =>
      have hgd : g ∈ ball (0 : ℂ) d := hrSub hg
      apply hMarked κS hκS hSm ρ hρ
        (by have := hWeight Γm hGm; linarith [Real.sqrt_nonneg Γm]) i g 1 base (v i g) hDirs
        (hGuard i g hgd) _ _ j
      · intro k
        have hmass := hPlaneSmall i g hgd k fun n _ => hGuard i g hgd n
        refine ⟨hmass.trans_lt ENNReal.ofReal_lt_top, ?_⟩
        calc
          _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(8*θ)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hTm) (hmass.trans (ENNReal.ofReal_le_ofReal haθ))
          _ = ENNReal.ofReal (1/8 : ℝ) := by rw [← ENNReal.ofReal_mul hθ.le]; congr 1; field_simp
          _ ≤ _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]; norm_num
      · let : IsEmpty (base.1 1) := ⟨fun l => PEmpty.elim l⟩
        change (∑' l : base.1 1, _) < ⊤
        rw [tsum_empty]
        exact ENNReal.zero_lt_top
  have hPairCap : ENNReal.ofReal (a+a+a) ≤ ENNReal.ofReal (1/(2*θk)) :=
    ENNReal.ofReal_le_ofReal (haTri.trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hTk (by norm_num))))
  have hConnCap : 320 * ENNReal.ofReal cT * ENNReal.ofReal θk * ENNReal.ofReal (a+a+a) ≤ 1/25 := by
    rw [← show ENNReal.ofReal (320 : ℝ) = 320 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 320),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h : 320*cT*θk*(a+a+a) ≤ 1/25 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTk (by positivity)) (by positivity)).trans haConn
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal h
  have hFinite (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) :
      ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
        nativeReceivingVacuum (D i) g L j ≠ 0 ∧
        ‖nativeKineticTestTwo (c i) L
          (gmt20NativePotential (packet7C3Parameters (D i)) packet7C3UVProfile (c i) packet7Gaussian g (j+1) L)‖ ≤ M := by
    as_aux_lemma =>
      let K := closedBall (0 : ℂ) r
      have hK : IsCompact K := isCompact_closedBall _ _
      have hSub : K ⊆ ball 0 ds := hrSub.trans (ball_subset_ball hds')
      have hNet := selectedPositionOrdinaryTrackSeed_finiteNet_of_uniformMeasures (D i) ds κS ρ hκS hρ1
        (u i) (v i) (data i).choose_spec.choose_spec.2.2.2.1
        (data i).choose_spec.choose_spec.2.2.2.2.1 (data i).choose_spec.choose_spec.2.2.2.2.2.2 K hK hSub
      have hF := hForce κ κS ρ hκ hκlt hSf (hWeight Γf hGf) hρ1 i (v i) K
      have hF' n ε (hε : (0 : ℝ≥0∞) < ε) := hF n
        (fun ε hε => by
          obtain ⟨S, hS⟩ := hNet ε hε
          exact ⟨S, fun g => hS g g.property⟩)
        (fun g hg k _ => hGuard i g (hrSub hg) k)
        (fun k _ => ⟨Q'*d, by positivity, fun g hg => (hq i g (hrSub hg) (k+1)).trans
          (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (hrSub hg)).le hQ')⟩)
        (fun g hg k _ => (hPlaneSmall i g (hrSub hg) k (fun n _ => hGuard i g (hrSub hg) n)).trans
          (ENNReal.ofReal_le_ofReal (haθ.trans
            (one_div_le_one_div_of_le (by positivity) (by linarith only [hTf, hθ])))))
        (fun g hg k _ => hMarkedFin i g hg k) n le_rfl ε hε
      refine hKinetic i base κ ρ r a hκ hWk (hWeight Γk hGk) hr ((half_le_self hd.le).trans hdk') ha hDirs
        hSmallT hPairCap hConnCap (u i) (v i) ?_ ?_ ?_ ?_ ?_ ?_ j
      · exact fun g hg n => hGuard i g (hrSub hg) n
      · intro g hg n l
        let g' : ball (0 : ℂ) d := ⟨g,hrSub hg⟩
        exact hContacts i g' n (hState i g' (n+1)).1 (hState i g' n).2.1
          (hState i g' n).2.2.1 (hState i g' (n+1)).2.2.2 l
      · exact fun g hg n => hPlane i g (hrSub hg) n
      · exact fun ε hε => (hSeedComp i ε hε).mono fun L hL g hg => hL g (hrSub hg)
      · exact (hSeedRows i).mono fun L hL g hg => hL g (hrSub (ball_subset_closedBall hg))
      · intro n ε hε
        obtain ⟨L₀, hL₀⟩ := hF' n ε hε
        filter_upwards [eventually_ge_atTop L₀] with L hL g hg hp
        exact hL₀ L hL g hg (pos_of_mul_pos_right hp (packet7InitialRadius_half_pos (D i)).le)
  have hPointEnd i g (hg : g ∈ ball (0 : ℂ) r) :=
    let hgd := hrSub (ball_subset_closedBall hg)
    hEnd i g 1 (v i g) ((mem_ball_zero_iff.mp hgd).trans_le hde') (hGuard i g hgd) (hq i g hgd)
      (fun j => (add_le_add (hMono j 0 (Y i g j)) (hMono j 0 (Z i g j))).trans
        (hPlaneStrong i g hgd j fun k _ => hGuard i g hgd k))
      (fun j => ⟨U i g j, (hState i ⟨g,hgd⟩ j).2.1, (hState i ⟨g,hgd⟩ j).2.2.2,
        (hState i ⟨g,hgd⟩ j).2.2.1⟩)
  let H' := max Hu H₁
  have hz i g (hg : g ∈ ball (0 : ℂ) r) j : ‖nativeStepRatio (D i) g j‖ ≤ H' * ‖g‖ := by
    cases j with
    | zero =>
      exact ((hUV i g ((mem_ball_zero_iff.mp (hrSub (ball_subset_closedBall hg))).trans_le hdu')).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    | succ j =>
      exact ((hPointEnd i g hg j).2.1).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hRate i g (hg : g ∈ ball (0 : ℂ) r) j :
      ‖packet7C3ComplexQuartic (D i) (j+1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        Q' * ‖g‖ * decay (1/2)^j :=
    (hInc i j g ((mem_ball_zero_iff.mp (hrSub (ball_subset_closedBall hg))).trans_le hdi')).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
        (pow_nonneg (decay_pos _).le _))
  obtain ⟨δ, A, hδ, hδr, hA, h⟩ := hAll P (hs.trans (min_le_right ..)) r F Q' H' hr hF.le hQ'
    (hHu.le.trans (le_max_left ..)) hz (fun i g hg => hq i g (hrSub (ball_subset_closedBall hg))) hRate
    (fun i g hg j => (hPointEnd i g hg j).1)
    (fun i j => by obtain ⟨_, _, h⟩ := hFinite i j; exact h.mono fun _ hL g hg => (hL g hg).1)
    (fun i j => by obtain ⟨M,hM,h⟩ := hFinite i j; exact ⟨M,hM,h.mono fun _ hL g hg => (hL g hg).2⟩)
    (fun i j g hg => (hPointEnd i g hg j).2.2)
  have hRequestedTrim : ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrimP
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGreq (by norm_num)) (sq_nonneg ρ)) (nativePositionPlaneTrimConstant_nonneg κ)
  refine ⟨δ, A, hδ, hδr.trans (half_le_self hd.le), hA, h, ?_, hWeight G hGreq, hRequestedTrim, B, hB, ?_⟩
  · dsimp [κ]; simp
  · intro i g j
    obtain ⟨_, hrows, hcmp, _⟩ := hState i g j
    exact ⟨hGuard i g.val g.property j, (hState i g (j+1)).2.2.2, hrows, hcmp,
      (hMono j 0 (Y i g.val j)).trans (le_self_add.trans
        (hPlaneStrong i g.val g.property j fun k _ => hGuard i g.val g.property k))⟩

/-- The matched signed contact identification feeds both the pointwise
receiving induction and the finite-prefix forcing estimate. The latter
supplies the uniform period bounds for the kinetic limits. -/
theorem selectedNativeAllDepthComparison_of_matchedContacts
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let c i := packet7InitialRadius (D i)
      (hR0 : Packet7R0QuarticIncrementRate D) →
      ∃ (d κ ρ : ℝ), 0 < d ∧ 0 < κ ∧ 0 < ρ ∧
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      ∃ (u : ∀ i, ball (0 : ℂ) d → ℝ → NativePositionWords base.2)
        (v : ∀ i, ball (0 : ℂ) d → NativePositionWords base.2),
      ∀ (hContacts : ∀ i (g : ball (0 : ℂ) d) (j : ℕ),
        let T (L : ℝ) := c i / 2 * L
        let U := nativePositionTorusTrack base (D i) g.val 0 (u i g)
        let Y := nativePositionPlaneTrack base (D i) g.val 1 0 (v i g)
        (∀ k ≤ j+1, ‖nativeStepRatio (D i) g.val k‖ ≤ 1/201) →
        (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim (c i) L) →ₗ[ℂ] ℂ),
          let mask := nativeReceivingLowModeProjection (c i) L j
          (∀ X, read (mask X) = read X) →
          HasSum (fun l => read (nativePositionTorusTrackRow base (D i) j L hT 0 (U j L) l))
            (read (mask (nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0)))) →
        Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ
          (R j) (R j) ((labels j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) →
        (∀ᶠ L in atTop, ∀ k < j+1, nativeReceivingVacuum (D i) g.val L k ≠ 0) →
        ∀ lab : NativePositionLocalLabel 0,
          nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP (D i) g.val j)
            nativePositionTrimGeometryP (nativeDivisor (D i) g.val j)
            (nativeDivisor (D i) g.val (j+1)) (Y j) 0 lab -
              nativePositionKineticContacts (D i) g.val (j+1) 0 lab =
                nativePositionPrescribedContacts (D i) g.val 1 (j+1) 0 lab),
      ∃ δ A : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < A ∧ ∀ i,
        (∀ g : ℝ, |g| < δ → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 δ)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) δ →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, hS, hCore⟩ := selectedNativeAllDepthComparison_of_neutralSeed support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D c hR0
  obtain ⟨d, κ, ρ, hd, hκ, hρ, u, v, _, _, h⟩ := hCore P hs 1 1 (by norm_num) hR0
  exact ⟨d, κ, ρ, hd, hκ, hρ, u, v, fun _ => by
    obtain ⟨δ, A, hδ, hδd, hA, hComparison, _⟩ := h
    exact ⟨δ, A, hδ, hδd, hA, hComparison⟩⟩

/-- The neutral selected seed supplies the ordinary contacts in the guarded
receiving induction. The quartic increment rate then yields the scalar
carry comparison on a single complex disc. -/
theorem selectedNativeAllDepthComparison_of_quarticIncrementRate
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      (hR0 : Packet7R0QuarticIncrementRate D) →
      ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ i,
        (∀ g : ℝ, |g| < δ → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 δ)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) δ →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, hS, hCore⟩ := selectedNativeAllDepthComparison_of_neutralSeed support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D hR0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, δ, A, hδ, _, hA, h, _⟩ := hCore P hs 1 1 (by norm_num) hR0
  exact ⟨δ, A, hδ, hA, h⟩

end TiltedIsing.Impl.Reference.Packet7R1
