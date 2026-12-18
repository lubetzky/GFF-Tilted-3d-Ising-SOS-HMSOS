-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
public import TiltedIsing.Impl.Reference.PositionTorusTrimMass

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
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
import TiltedIsing.Impl.Reference.PositionOrdinaryTrackForcingStep
import TiltedIsing.Impl.Reference.PositionOrdinaryUniformMaskedRows
import Mathlib.Tactic

/-! # Ordinary receiving budgets for the sharp marked contraction -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem selectedNativeSharpReceivingRows_of_quarticIncrementRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (θ₀ Γ₀ cap : ℝ) (hθ₀ : 0 < θ₀) (hΓ₀ : 1 ≤ Γ₀) (hcap : 0 < cap) :
    let D := packet7C3SelectedChart P
    let c i := packet7InitialRadius (D i)
    Packet7R0QuarticIncrementRate D →
    ∃ r κ ρ e B : ℝ, 0 < r ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20 * Real.sqrt Γ₀ ≤ ρ ∧
      0 < e ∧ θ₀ * e ≤ 1/2 ∧ 0 < B ∧
      512*Γ₀ / (((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 ∧
      64*nativePositionTorusTrimCost κ*θ₀*e ≤ 3/100 ∧
      ∀ i,
        (∀ g ∈ ball (0 : ℂ) r, ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ 1/201) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
          nativeReceivingVacuum (D i) g L j ≠ 0) ∧
        ∃ u : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          SelectedOrdinaryUniformReceivingRows (D i) r κ ρ e u ∧
          ∀ g ∈ ball (0 : ℂ) r, g ≠ 0 → ∀ j,
            ∀ᶠ L : ℝ in atTop,
              let labels := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
              let R : ℝ := ((2 : ℝ)^j)⁻¹
              nativeJetFamilyMassAt (labels.degree 0) (packet7InitialRadius (D i)/2*L) κ ρ R R
                (labels.directions 0)
                (nativePositionTorusTrack nativePositionOrdinaryTrackSeedLabels (D i) g 0 (u g) j L 0)
                  ≤ ENNReal.ofReal (B * ‖g‖) := by
  intro D c hR0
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
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hCompare⟩ :=
    selectedPositionOrdinaryTracks_uniformComparison_of_forcing P
  obtain ⟨θr, Γr, κr, dr, hθr, hΓr, hκr, hdr, hRows⟩ :=
    selectedPositionOrdinaryTrack_uniformRows_of_uniformMass P
  let S := selectedPositionOrdinaryTrackSeed_uniformComparison_neutral P
  let Γ := max Γp (max Γb (max Γm (max Γf (max Γk (max Γa (max Γc (max Γr (2*Γ₀))))))))
  have hGp : Γp ≤ Γ := by dsimp [Γ]; simp
  have hGb : Γb ≤ Γ := by dsimp [Γ]; simp
  have hGm : Γm ≤ Γ := by dsimp [Γ]; simp
  have hGf : Γf ≤ Γ := by dsimp [Γ]; simp
  have hGk : Γk ≤ Γ := by dsimp [Γ]; simp
  have hGa : Γa ≤ Γ := by dsimp [Γ]; simp
  let θ := max θp (max θm (max θf (max θk (max θa (max θc (max θr θ₀))))))
  have hTp : θp ≤ θ := le_max_left ..
  have hTm : θm ≤ θ := (le_max_left ..).trans (le_max_right ..)
  have hTf : θf ≤ θ := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hTk : θk ≤ θ := by dsimp [θ]; simp
  have hTa : θa ≤ θ := by dsimp [θ]; simp
  have hTc : θc ≤ θ := by dsimp [θ]; simp
  have hTr : θr ≤ θ := by dsimp [θ]; simp
  have hT₀ : θ₀ ≤ θ := by dsimp [θ]; simp
  let κS := min S.choose (min κb (min κm κf))
  have hS0 : κS ≤ S.choose := min_le_left ..
  have hSb : κS ≤ κb := (min_le_right ..).trans (min_le_left ..)
  have hSm : κS ≤ κm := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hSf : κS ≤ κf := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..)))
  let κ := min (κS/2) (min κp (min κk (min κa (min κn (min κc (min κr cap))))))
  have hW0 : κ ≤ κS/2 := min_le_left ..
  have hWp : κ ≤ κp := by dsimp [κ]; simp
  have hWk : κ ≤ κk := by dsimp [κ]; simp
  have hWa : κ ≤ κa := by dsimp [κ]; simp
  have hWn : κ ≤ κn := by dsimp [κ]; simp
  have hθ : 0 < θ := hθp.trans_le hTp
  have hΓ : 1 ≤ Γ := hΓp.trans hGp
  have hκS : 0 < κS := lt_min S.choose_spec.1 (lt_min hκb (lt_min hκm hκf))
  have hκ : 0 < κ := lt_min (half_pos hκS) (lt_min hκp (lt_min hκk (lt_min hκa (lt_min hκn (lt_min hκc (lt_min hκr hcap))))))
  have hκlt : κ < κS := hW0.trans_lt (half_lt_self hκS)
  obtain ⟨ρ, hρ1, hρΓ, hTrimP, hTrimS, hTrimT⟩ := nativePosition_forcingWeights_choice Γ κ κS hΓ
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  let cT := nativePositionTorusTrimCost κ
  have hcT : 0 ≤ cT := by dsimp [cT, nativePositionTorusTrimCost]; positivity
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hSmallS : 512*Γb/ρ^2 * nativePositionPlaneTrimConstant κS ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGb (by norm_num)) (sq_nonneg ρ)) (nativePositionPlaneTrimConstant_nonneg κS)).trans hTrimS
  have hSmallT : ENNReal.ofReal (512*Γk/ρ^2*cT) ≤ 1/25 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGk (by norm_num)) (sq_nonneg ρ)) hcT)).trans hTrimT
  obtain ⟨dq, hdq, Q, hQ, hQuartic⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hR0
  let Q' := Q
  have hQ' := hQ
  let H := S.choose_spec.2 ρ hρ1
  let ds := H.choose
  let C := H.choose_spec.choose
  have hds : 0 < ds := H.choose_spec.choose_spec.1
  have hC : 0 < C := H.choose_spec.choose_spec.2.1
  obtain ⟨B, db, hB, hdb, hPlaneMass⟩ := hPlaneMass κS hκS hSb ρ hρ
    (by have := hWeight Γb hGb; linarith [Real.sqrt_nonneg Γb]) hSmallS Q' C hQ' hC.le
  let d₀ := min dp (min db (min ds (min dq (min dk (min da dr)))))
  have hd₀ : 0 < d₀ := lt_min hdp (lt_min hdb (lt_min hds (lt_min hdq (lt_min hdk (lt_min hda hdr)))))
  let activityCap := min (1/(8*θp)) (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72 * (Np + 8 * θp + 1))))
  have hActivityCap : 0 < activityCap := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨d, a, hd, hd₀', ha, hBa, hacap, haθ, haTri, haConn⟩ :=
    nativePosition_forcingDisc_choice B θ cT d₀ activityCap hB.le hθ hcT hd₀ hActivityCap
  have hdp' : d ≤ dp := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hdb' : d ≤ db := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hds' : d ≤ ds := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hdq' : d ≤ dq := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hdk' : d ≤ dk := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hda' : d ≤ da := hd₀'.le.trans (by dsimp [d₀]; simp)
  have hdr' : d ≤ dr := hd₀'.le.trans (by dsimp [d₀]; simp)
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
    (hQuartic i g ((mem_ball_zero_iff.mp hg).trans_le hdq')).2.2 j
  have hSeedRows i := (hSide i).mono fun L hL g (hg : g ∈ ball (0 : ℂ) d) =>
    (data i).choose_spec.choose_spec.1 L hL g (ball_subset_ball hds' hg)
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
  have hBudget (t : ℝ) (ht : 0 < t) (hle : t ≤ θ) : t*(2*a) ≤ 1/2 := by
    have hta := haθ.trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hle (by norm_num)))
    have := (le_div_iff₀ (by positivity : 0 < 8*t)).mp hta
    linarith
  have hΓscale : 2*Γ₀ ≤ Γ := by dsimp [Γ]; simp
  have hΓbase : Γ₀ ≤ Γ := le_trans (by linarith only [hΓ₀]) hΓscale
  have hUnary₀ : 512*Γ / ρ^2 * cT ≤ 1/25 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/25)).mp
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 25),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simpa only [cT] using hTrimT
  have hUnary : 512*Γ₀ / (((24/25 : ℝ)*ρ)^2) * cT ≤ 3/100 := by
    have hBound : 512*(2*Γ₀) / ρ^2 * cT ≤ 1/25 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΓscale (by norm_num)) (sq_nonneg ρ)) hcT).trans hUnary₀
    calc
      _ = (625/1152) * (512*(2*Γ₀) / ρ^2 * cT) := by field_simp; ring
      _ ≤ (625/1152) * (1/25) := mul_le_mul_of_nonneg_left hBound (by norm_num)
      _ ≤ _ := by norm_num
  have hConnected : 64*cT*θ₀*(2*a) ≤ 3/100 := by
    calc
      _ = θ₀*(64*cT*(2*a)) := by ring
      _ ≤ θ*(64*cT*(2*a)) := mul_le_mul_of_nonneg_right hT₀ (by positivity)
      _ = (2/15) * (320*cT*θ*(a+a+a)) := by ring
      _ ≤ (2/15) * (1/25) := mul_le_mul_of_nonneg_left haConn (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨r,κ,ρ,2*a,2*B,hr,hκ,(by dsimp [κ]; simp),hρ,hWeight Γ₀ hΓbase,
    by positivity,hBudget θ₀ hθ₀ hT₀,by positivity,hUnary,hConnected,?_⟩
  intro i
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
  have hContactsK (g : K) n l :=
    let g' : ball (0 : ℂ) d := ⟨g.val, hrSub g.property⟩
    hContacts i g' n (hState i g' (n+1)).1 (hState i g' n).2.1
      (hState i g' n).2.2.1 (hState i g' (n+1)).2.2.2 l
  have hSeedR := (hSeedRows i).mono fun L hL (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) =>
    hL g (hrSub (ball_subset_closedBall hg))
  have hMassBudget : ENNReal.ofReal θr * ENNReal.ofReal (2*a) ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul hθr.le, ← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num]
    exact ENNReal.ofReal_le_ofReal (hBudget θr hθr hTr)
  have hCompareBudget : ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a ≤
      ENNReal.ofReal (1/(2*θc)) := by
    rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_add (by positivity) ha.le]
    refine ENNReal.ofReal_le_ofReal (haTri.trans ?_)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hTc (by norm_num))
  have hDiff := (hCompare i base κ ρ hκ (by dsimp [κ]; simp) (hWeight Γc (by dsimp [Γ]; simp))
    hDirs K (fun g => u i g.val) (fun g => v i g.val) (ENNReal.ofReal a) (ENNReal.ofReal a)
    (ENNReal.ofReal_pos.mpr ha) hCompareBudget
    (fun g => hGuard i g.val (hrSub g.property))
    hContactsK (fun g => hPlane i g.val (hrSub g.property))
    (fun ε hε => (hSeedComp i ε hε).mono fun L hL g => by
      simp only [nativePositionTrackLabels, pow_zero, inv_one, nativePositionTorusTrack,
        nativeJetRecursiveTrack, nativePositionPlaneTrack]
      exact hL g.val (hrSub g.property))
    (fun n ε hε => by
      obtain ⟨L₀,hL₀⟩ := hF' n ε hε
      filter_upwards [eventually_ge_atTop L₀] with L hL g
      dsimp only
      split
      · rename_i hT
        exact hL₀ L hL g.val g.property
          (pos_of_mul_pos_right hT (packet7InitialRadius_half_pos (D i)).le)
      · exact zero_le)).1
  have hMass j : ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      nativeJetFamilyMassAt ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U i g j L 0) ≤ ENNReal.ofReal (2*a) := by
    filter_upwards [hDiff j (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha),
      eventually_gt_atTop (0 : ℝ)] with L hL hLp g hg
    let g' : K := ⟨g, ball_subset_closedBall hg⟩
    letI : Fact (0 < R j * T i L) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos (D i)) hLp)⟩
    have hΔ : nativeJetFamilyMassAt ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U i g j L 0 - Y i g j 0) ≤ ENNReal.ofReal a := hL g'
    have hPlane' := (nativeJetFamilyMassAt_le_plane ((labels j).degree 0)
      (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩) (T i L) κ ρ (R j) (R j) hκ.le
      ((labels j).directions 0) (Y i g j 0)).trans (hPlane i g (hrSub g'.property) j)
    have hTria := nativeJetFamilyMass_sub_le ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
      ((labels j).directions 0) (U i g j L 0) (Y i g j 0) 0
    simp only [Pi.zero_apply, sub_zero] at hTria
    simp only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T i L)] at hΔ hPlane' ⊢
    exact hTria.trans ((add_le_add hΔ hPlane').trans_eq (by
      rw [← ENNReal.ofReal_add ha.le ha.le, two_mul]))
  have hPrepared := hRows i base (u i) r κ ρ ((half_le_self hd.le).trans hdr') hκ
    (by dsimp [κ]; simp) (hWeight Γr (by dsimp [Γ]; simp)) hDirs
    (fun n g hg => (hGuard i g (hrSub (ball_subset_closedBall hg)) n).trans (by norm_num))
    hSeedR (fun j => (hMass j).mono fun L hL g hg =>
      (mul_le_mul' le_rfl (hL g hg)).trans (by simpa only [one_div] using hMassBudget))
  refine ⟨fun g hg j => hGuard i g (hrSub (ball_subset_closedBall hg)) j, ?_, u i, ?_, ?_⟩
  · intro j
    exact (hPrepared (j+1)).mono fun L hL g hg => (hL g hg).2 j (Nat.lt_succ_self j)
  · dsimp only [SelectedOrdinaryUniformReceivingRows]
    intro j
    filter_upwards [hMass j, hPrepared j] with L hM hL g hg
    refine ⟨hM g hg, ?_⟩
    intro hT read hmask
    simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, if_true, zero_add] using
      (hL g hg).1 hT read hmask

  · intro g hg hne j
    let g' : K := ⟨g, ball_subset_closedBall hg⟩
    have hPrice : 0 < B*‖g‖ := mul_pos hB (norm_pos_iff.mpr hne)
    filter_upwards [hDiff j (ENNReal.ofReal (B*‖g‖)) (ENNReal.ofReal_pos.mpr hPrice),
      eventually_gt_atTop (0 : ℝ)] with L hL hLp
    let : Fact (0 < R j * T i L) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos (D i)) hLp)⟩
    have hΔ : nativeJetFamilyMassAt ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U i g j L 0 - Y i g j 0) ≤ ENNReal.ofReal (B*‖g‖) := hL g'
    have hY : mass κ j 0 (Y i g j 0) ≤ ENNReal.ofReal (B*‖g‖) :=
      (hMono j 0 (Y i g j)).trans (le_self_add.trans
        (hPlaneStrong i g (hrSub g'.property) j (fun k _ => hGuard i g (hrSub g'.property) k)))
    have hPlane' := (nativeJetFamilyMassAt_le_plane ((labels j).degree 0)
      (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩) (T i L) κ ρ (R j) (R j) hκ.le
      ((labels j).directions 0) (Y i g j 0)).trans hY
    have hTria := nativeJetFamilyMass_sub_le ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
      ((labels j).directions 0) (U i g j L 0) (Y i g j 0) 0
    simp only [Pi.zero_apply, sub_zero] at hTria
    change nativeJetFamilyMassAt ((labels j).degree 0) (T i L) κ ρ (R j) (R j)
      ((labels j).directions 0) (U i g j L 0) ≤ _
    simp only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T i L)] at hΔ hPlane' ⊢
    exact hTria.trans ((add_le_add hΔ hPlane').trans_eq (by
      rw [← ENNReal.ofReal_add hPrice.le hPrice.le]
      congr 1
      ring))

/-- The uniform ordinary receiving budget fits the unary and connected
reserves of the marked contraction. At each nonzero coupling, the actual
finite-period ordinary rows also have an eventual activity bound linear
in the coupling. -/
theorem selectedNativeSharpReceivingRows_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (θ₀ Γ₀ cap : ℝ), 0 < θ₀ → 1 ≤ Γ₀ → 0 < cap →
      let D := packet7C3SelectedChart P
    ∃ r κ ρ e B : ℝ, 0 < r ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20 * Real.sqrt Γ₀ ≤ ρ ∧
      0 < e ∧ θ₀ * e ≤ 1/2 ∧ 0 < B ∧
      512*Γ₀ / (((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 ∧
      64*nativePositionTorusTrimCost κ*θ₀*e ≤ 3/100 ∧
      ∀ i,
        (∀ g ∈ ball (0 : ℂ) r, ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ 1/201) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
          nativeReceivingVacuum (D i) g L j ≠ 0) ∧
        ∃ u : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          SelectedOrdinaryUniformReceivingRows (D i) r κ ρ e u ∧
          ∀ g ∈ ball (0 : ℂ) r, g ≠ 0 → ∀ j,
            ∀ᶠ L : ℝ in atTop,
              let labels := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
              let R : ℝ := ((2 : ℝ)^j)⁻¹
              nativeJetFamilyMassAt (labels.degree 0) (packet7InitialRadius (D i)/2*L) κ ρ R R
                (labels.directions 0)
                (nativePositionTorusTrack nativePositionOrdinaryTrackSeedLabels (D i) g 0 (u g) j L 0)
                  ≤ ENNReal.ofReal (B * ‖g‖) := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ := selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨S, hS, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ (⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩) hV2 hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs θ₀ Γ₀ cap hθ₀ hΓ₀ hcap
  exact selectedNativeSharpReceivingRows_of_quarticIncrementRate P θ₀ Γ₀ cap hθ₀ hΓ₀ hcap
    (hRate W s b P hs)

end TiltedIsing.Impl.Reference.Packet7R1
