-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelection
public import TiltedIsing.Impl.Reference.Geometric
import TiltedIsing.Impl.Reference.PositionRestartGuardedRun
import TiltedIsing.Impl.Reference.PositionUniformRestartReadouts
import TiltedIsing.Impl.Reference.QuarticRestartAnalyticAssembly
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.PositionEndpointWeights
import all TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
import Mathlib.Tactic

/-! # The C.3 native quartic restart on the selected family -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A complex flat-beta estimate closes the native ordinary restart.
The compact-disc period thresholds are obtained from the same neutral
seed and signed successor rows used in the guarded induction. -/
theorem selectedNativeQuarticRestartEstimates_of_complexFlatBeta
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ {e C : ℝ}, 0 < e → 0 ≤ C →
      (∀ i j (p : ℂ), ‖p‖ < e → ‖coefficientRgComplexReferencePrefixBeta
        (packet7C3SelectedChart P i) j (fun _ => p)‖ ≤ C * ‖p‖^2 * decay (1/2)^j) →
      Packet7C3NativeQuarticRestartEstimates (packet7C3SelectedChart P) := by
  classical
  obtain ⟨S₁,hS₁,hRun⟩ := selectedPositionRestartRun_of_neutralSeed_and_complexFlatBeta support hsupport
  obtain ⟨S₂,η,hS₂,hη,hFinish⟩ :=
    selectedNativeQuarticRestartEstimates_of_uniformPositiveReadouts_and_signedEndpoints support hsupport
  refine ⟨min S₁ S₂,lt_min hS₁ hS₂,?_⟩
  intro W b s P hs e C he hC hFlat
  obtain ⟨Γr,κr,hΓr,hκr,hRestart⟩ := hRun P (hs.trans (min_le_left ..)) he hC hη hFlat
  obtain ⟨κs,hκs,hSeed⟩ := selectedPositionOrdinaryTrackSeed_uniformComparison_neutral P
  obtain ⟨θf,Γf,κf,hθf,hΓf,hκf,hForcing⟩ := selectedPositionOrdinaryTrack_forcing_uniform_of_seedNet P
  obtain ⟨θm,Γm,κm,hθm,hΓm,hκm,hMarked⟩ := selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity P
  obtain ⟨θc,Γc,κc,hθc,hΓc,hκc,hComparison⟩ := selectedPositionOrdinaryTracks_uniformComparison_of_forcing P
  obtain ⟨θb,Γb,κb,db,hθb,hΓb,hκb,hdb,hBounds⟩ := selectedPositionRestartReadouts_bounds_of_uniformComparison P
  let Γ := max Γr (max Γf (max Γm (max Γc Γb)))
  let θ := max θf (max θm (max θc θb))
  have hΓ : 1 ≤ Γ := hΓr.trans (by dsimp [Γ]; simp)
  have hθ : 0 < θ := hθf.trans_le (by dsimp [θ]; simp)
  let κ' := min κs (min κr (min κf κm))
  let κ := min (κ'/2) (min κc κb)
  have hκ' : 0 < κ' := lt_min hκs (lt_min hκr (lt_min hκf hκm))
  have hκ : 0 < κ := lt_min (half_pos hκ') (lt_min hκc hκb)
  have hκlt : κ < κ' := (min_le_left ..).trans_lt (half_lt_self hκ')
  obtain ⟨ρ,hρpos,hρΓ,hTrimP,_⟩ := nativePosition_endpointWeight_choice Γ κ'
  have hρ : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    linarith
  have hDegree {G : ℝ} (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hPTrim : ENNReal.ofReal (512*Γr/ρ^2*nativePositionPlaneTrimConstant κ') ≤ 1/25 := by
    have hG : Γr ≤ Γ := le_max_left ..
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ'))).trans hTrimP
  let a := 1/(8*θ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hθa : θ*a ≤ 1/8 := le_of_eq (by dsimp [a]; field_simp)
  have hSmall (p : ℝ) (hp : 0 < p) (hpθ : p ≤ θ) : p*a ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right hpθ ha.le).trans hθa
  have ha₁₂ (p : ℝ) (hp : 0 < p) (hpθ : p ≤ θ) : a ≤ 1/(4*p) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hSmall p hp hpθ])
  have hAct : ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a ≤ ENNReal.ofReal (1/(2*θc)) := by
    rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_add (by positivity) ha.le]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr
      (by linarith [hSmall θc hθc (by dsimp [θ]; simp)]))
  have hReadAct : ENNReal.ofReal θb*(ENNReal.ofReal a+ENNReal.ofReal a) ≤ 1/2 := by
    rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul hθb.le]
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal
      (show θb*(a+a) ≤ 1/2 by linarith [hSmall θb hθb (by dsimp [θ]; simp)])
  obtain ⟨ds,C₀,hds,hC₀,hSeed⟩ := hSeed ρ hρ
  obtain ⟨dr,B,Q,F,hdr,hB,hQ,hF,hBr,hPoint⟩ := hRestart κ' ρ hκ' (by dsimp [κ']; simp)
    (hDegree (by dsimp [Γ]; simp)) hPTrim C₀ a hC₀.le ha
  let d := min (min ds dr / 2) db
  have hd : 0 < d := lt_min (half_pos (lt_min hds hdr)) hdb
  have hds' : d < ds := (min_le_left ..).trans_lt
    (((half_lt_self (lt_min hds hdr)).trans_le (min_le_left ..)))
  have hdr' : d < dr := (min_le_left ..).trans_lt
    (((half_lt_self (lt_min hds hdr)).trans_le (min_le_right ..)))
  have hdB : d ≤ db := min_le_right ..
  let base := nativePositionOrdinaryTrackSeedLabels
  have hDirs : ∀ m l k, (base.2.directions m l k).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  choose u v hSeedRows hTorus hSeedMass hDiff hEnv hNeutral hSeedLimit using
    fun i => hSeed i κ' hκ' (show κ' ≤ κs by dsimp [κ']; simp)
  let K := closedBall (0 : ℂ) d
  have hSub : K ⊆ ball 0 ds := fun _ hg => mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hg).trans_lt hds')
  have hState (i : W.weights × DressedSourceParameter s.val b) (g : K) :=
    hPoint i g.val ((mem_closedBall_zero_iff.mp g.property).trans_lt hdr') (u i g) (v i g)
      (hNeutral i g)
      (by
        filter_upwards [(tendsto_id.const_mul_atTop
          (packet7InitialRadius_half_pos (packet7C3SelectedChart P i))).eventually_ge_atTop 1]
          with L hL
        exact hSeedRows i L hL g (hSub g.property))
      (by
        simp only [pow_zero, inv_one, nativePositionTrackLabels, nativePositionTorusTrack,
          nativeJetRecursiveTrack, nativePositionPlaneTrack]
        exact ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
          (hSeedLimit i ε hε).mono fun L hL => hL g (hSub g.property))
      (by simpa only [pow_zero, inv_one, nativePositionTrackLabels, nativePositionPlaneTrack]
        using hSeedMass i g (hSub g.property))
  have hPositive (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) :
      ∃ M ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g (j+1) L
        ‖nativeKineticTestTwo c L V‖ ≤ M ∧ ‖quarticKernel c L V‖ ≤ M ∧ nativeReceivingVacuum D g L j ≠ 0 := by
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let labels j := (nativePositionTrackLabels base j).2
    let Y g := nativePositionPlaneTrack base D g 1 0 (v i g)
    let U g := nativePositionTorusTrack base D g 0 (u i g)
    have hPlane' (g : K) j : nativeJetPlaneFamilyMass ((labels j).degree 0) κ' ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal a :=
      ((hState i g).2 j).2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp g.property) hB.le).trans
          ((mul_le_mul_of_nonneg_left hdr'.le hB.le).trans hBr)))
    have hPlane (g : K) j : nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal a :=
      (nativeJetPlaneFamilyMass_mono_spatial _ (fun l => ⟨.inl ⟨0,(labels j).positive 0 l⟩⟩)
        hκlt.le ρ (R j) (R j) _ _).trans (hPlane' g j)
    have hz (g : K) j : ‖nativeStepRatio D g j‖ ≤ 1/201 :=
      (((hState i g).2 j).1).trans (min_le_right ..)
    have hMarked' (g : K) k : nativeJetPlaneFamilyMass ((labels k).degree 1) κ' ρ (R k) (R k)
        ((labels k).directions 1) (Y g k 1) < ⊤ := by
      have hSeed' : nativeJetPlaneFamilyMass (base.2.degree 1) κ' ρ 1 1 (base.2.directions 1)
          (v i g 1) < ⊤ := by
        change (∑' l : PEmpty, _) < ⊤
        simp
      have hθm' : θm ≤ θ := by dsimp [θ]; simp
      have hCap : ENNReal.ofReal θm*ENNReal.ofReal a ≤ 1/2 := by
        rw [← ENNReal.ofReal_mul hθm.le]
        simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal
          (show θm*a ≤ 1/2 by linarith [hSmall θm hθm hθm'])
      have hρm := hDegree (G := Γm) (by dsimp [Γ]; simp)
      exact hMarked κ' hκ' (by dsimp [κ']; simp) ρ hρpos (by linarith [Real.sqrt_nonneg Γm])
        i g 1 base (v i g) hDirs (hz g)
        (fun j => ⟨(hPlane' g j).trans_lt ENNReal.ofReal_lt_top,
          (mul_le_mul' le_rfl (hPlane' g j)).trans hCap⟩)
        (by simpa only [nativePositionTrackLabels, nativePositionPlaneTrack, R, pow_zero, inv_one] using hSeed') k
    have hNet := selectedPositionOrdinaryTrackSeed_finiteNet_of_uniformMeasures D ds κ' ρ hκ' hρ
      (u i) (v i) (hDiff i) (hEnv i) (hSeedLimit i) K (isCompact_closedBall _ _) hSub
    have hForce (n : ℕ) := hForcing κ κ' ρ hκ hκlt (by dsimp [κ']; simp)
      (hDegree (by dsimp [Γ]; simp)) hρ i (v i) K n
      (fun ε hε => by
        obtain ⟨S,hS⟩ := hNet ε hε
        exact ⟨S,fun g => hS g g.property⟩)
      (fun g hg k _ => hz ⟨g,hg⟩ k)
      (fun k _ => ⟨Q*d,by positivity,fun g hg => (((hState i ⟨g,hg⟩).2 (k+1)).2.1).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hg) hQ)⟩)
      (fun g hg k _ => (hPlane' ⟨g,hg⟩ k).trans
        (ENNReal.ofReal_le_ofReal (ha₁₂ θf hθf (by dsimp [θ]; simp))))
      (fun g hg k _ => hMarked' ⟨g,hg⟩ k)
    have hSeedCmp (ε : ℝ≥0∞) (hε : 0 < ε) := (hSeedLimit i ε hε).mono fun L hL (g : K) =>
      (nativeJetFamilyMassAt_mono_spatial (base.2.degree 0)
        (fun l => ⟨.inl ⟨0,base.2.positive 0 l⟩⟩) (T L) hκlt.le ρ 1 1
        (base.2.directions 0) (u i g L 0-v i g 0)).trans (hL g (hSub g.property))
    have hUniform := (hComparison i base κ ρ hκ (by dsimp [κ]; simp)
      (hDegree (by dsimp [Γ]; simp)) hDirs K (fun g => u i g) (fun g => v i g)
      (ENNReal.ofReal a) (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha) hAct hz
      (fun g k => ((hState i g).2 k).2.2.2.2.2.2.1) hPlane
      (fun ε hε => by
        change ∀ᶠ L in atTop, ∀ g : K, nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ
          ((2 : ℝ)^0)⁻¹ ((2 : ℝ)^0)⁻¹ (base.2.directions 0) (u i g L 0-v i g 0) ≤ ε
        simpa only [pow_zero, inv_one] using hSeedCmp ε hε)
      (fun k ε hε => by
        obtain ⟨L₀,hL₀⟩ := hForce k k le_rfl ε hε
        filter_upwards [eventually_ge_atTop L₀] with L hL g
        dsimp only
        split
        · rename_i hp
          exact hL₀ L hL g g.property (pos_of_mul_pos_right hp (packet7InitialRadius_half_pos D).le)
        · exact bot_le)).1
    have hRows' : ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ (hT : 0 < T L)
        (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g 0 L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0))) := by
      filter_upwards [(tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1]
        with L hL g hg
      exact hSeedRows i L hL g (hSub (ball_subset_closedBall hg))
    exact hBounds i base κ ρ d hκ (by dsimp [κ]; simp) (hDegree (by dsimp [Γ]; simp))
      hdB hDirs (u i) (v i) a ha hReadAct (fun g hg k => (hz ⟨g,hg⟩ k).trans (by norm_num))
      hRows' (fun g hg => hPlane ⟨g,hg⟩) (fun k ε hε => (hUniform k ε hε).mono fun _ h g hg => h ⟨g,hg⟩) j
  exact hFinish P (hs.trans (min_le_right ..)) hd hF hPositive
    (fun i j g hg => ((hState i ⟨g,ball_subset_closedBall hg⟩).2 j).2.2.2.2.2.1)
    (fun i j g hg => ((hState i ⟨g,ball_subset_closedBall hg⟩).2 j).1.trans
      (min_le_min le_rfl (by norm_num)))
    (fun i g hg => (hState i ⟨g,ball_subset_closedBall hg⟩).1)
    (fun i g hg j => ((hState i ⟨g,ball_subset_closedBall hg⟩).2 j).2.2.2.2.2.2.2)

/-- The printed trajectory input suffices for the native
quartic restart estimates on a selected scale cap. -/
theorem selectedNativeQuarticRestartEstimates_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      Packet7C3NativeQuarticRestartEstimates (packet7C3SelectedChart P) := by
  obtain ⟨S₀,hS₀,hV2⟩ := GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨S₁,r,C,hS₁,_,hr,hC,hFlat⟩ :=
    packet7C3Selected_complexFlatBeta_of_printedLocalizationV2 support hsupport S₀ hS₀ hV2 hPrinted
  obtain ⟨S₂,hS₂,hRun⟩ := selectedNativeQuarticRestartEstimates_of_complexFlatBeta support hsupport
  refine ⟨min S₁ S₂,lt_min hS₁ hS₂,?_⟩
  intro W b s P hs
  exact hRun P (hs.trans (min_le_right ..)) hr hC.le
    (hFlat W s b P (hs.trans (min_le_left ..)))

end TiltedIsing.Impl.Reference.Packet7R1
