-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.W4CenteredPairAssembly
import TiltedIsing.Impl.Reference.W4MarkedDepthOneLimit
import TiltedIsing.Impl.Reference.W4OrdinaryDepthOneLimit
import TiltedIsing.Impl.Reference.W4OrdinarySeedComparison
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import Mathlib.Tactic

/-! # W4 pair-mass assembly with the ordinary shell comparison -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- On the common selected disc, the marked depth-one comparison and the
ordinary depth-one comparison give the literal W4 pair-mass clause.
The row-identification antecedent is the one in that clause. -/
theorem packet7W4_centeredPairMassLimit_of_proposition10_and_seedData
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ θ Γ : ℝ, 1 ≤ θ ∧ 1 ≤ Γ ∧
    ∀ ρ : ℝ, 20 * Real.sqrt Γ ≤ ρ →
    ∃ cap d : ℝ, 0 < cap ∧ 0 < d ∧
    ∀ (R ε κ C B : ℝ) (hκ : 0 < κ), κ ≤ cap → R ≤ d → 0 ≤ C → C * R < 1/(8*θ) →
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (seedT : {z : ℂ // z ∈ ball (0 : ℂ) R} → ℝ →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (seedP : {z : ℂ // z ∈ ball (0 : ℂ) R} →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
      (∀ g : {z : ℂ // z ∈ ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
        Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g)) →
      Packet7W4CombinedSeedPlaneMass P i R ε κ ρ B seedP →
      Packet7W4PlaneSeedIdentification P i R seedP →
      Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT seedP U V := by
  obtain ⟨S, hS, hShift⟩ :=
    selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d₁, A₁, hd₁, hA₁, hRatio⟩ := hShift P hs
  obtain ⟨d₀, A₀, hd₀, hA₀, hUV⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨θm, Γm, hθm, hΓm, hMarked⟩ := selectedNativeW4_markedDepthOne_tendsto_of_seedData P
  obtain ⟨θo, Γo, κo, dOrd, hθo, hΓo, hκo, hdo, hOrdinary⟩ :=
    selectedW4OrdinaryTrack_depthOne_tendsto_of_neutralSeedData P
  let θ := max θm θo
  let Γ := max Γm Γo
  refine ⟨θ, Γ, hθm.trans (le_max_left ..), hΓm.trans (le_max_left ..), ?_⟩
  intro ρ hρ
  have hWeight {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  obtain ⟨cap, dm, hcap, hdm, hMark⟩ := hMarked ρ (hWeight (le_max_left ..))
  let d := min (min dm dOrd) (min d₀ (min d₁ (1/(201*(A₀+A₁)))))
  have hd : 0 < d := lt_min (lt_min hdm hdo) (lt_min hd₀ (lt_min hd₁ (by positivity)))
  refine ⟨min cap κo, d, lt_min hcap hκo, hd, ?_⟩
  intro R ε κ C B hκ hcap' hRd hC hSmall i seedT seedP U V hSeed hMass hId
  apply packet7W4_centeredPairMassLimit_of_sectorLimits P i R ε κ ρ seedT seedP U V hκ.le
  intro g hg
  let D := packet7C3SelectedChart P i
  have hgd : ‖g.val‖ < d := (mem_ball_zero_iff.mp g.property).trans_le hRd
  have h0 := (hUV i g.val (hgd.trans_le ((min_le_right ..).trans (min_le_left ..)))).1
  have h1 := (hRatio i 0 g.val (mem_ball_zero_iff.mpr
    (hgd.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))).1
  simp only [pow_zero, mul_one] at h1
  have hb : (A₀+A₁) * ‖g.val‖ ≤ 1/201 := by
    have hh := mul_le_mul_of_nonneg_left (hgd.le.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))) (add_nonneg hA₀.le hA₁.le)
    refine hh.trans_eq ?_
    field_simp [(add_pos hA₀ hA₁).ne']
  have hz0 : ‖nativeStepRatio D g.val 0‖ ≤ 1/201 :=
    h0.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₁.le) (norm_nonneg _)).trans hb)
  have hz1 : ‖nativeStepRatio D g.val 1‖ ≤ 1/201 := calc
    _ = ‖(nativeStepRatio D g.val 1 - nativeStepRatio D g.val 0) + nativeStepRatio D g.val 0‖ :=
      congrArg norm (sub_add_cancel _ _).symm
    _ ≤ _ := norm_add_le _ _
    _ ≤ A₁ * ‖g.val‖ + A₀ * ‖g.val‖ := add_le_add h1 h0
    _ ≤ 1/201 := by rw [← add_mul, add_comm A₁ A₀]; exact hb
  have hActivity {a : ℝ} (ha : 0 < a) (haθ : a ≤ θ) : C * ‖g.val‖ < 1/(8*a) :=
    ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp g.property).le hC).trans_lt hSmall).trans_le
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hNeutral (l : nativePositionOrdinaryTrackSeedLabels.1 0) :
      PlaneFlavourNeutral D (nativePositionOrdinaryTrackSeedLabels.2.colors 0 l) ∨
        seedP g 0 l = 0 := by
    have hEq : seedP g 0 l = selectedOrdinaryUVSeedWords P i g.val 0 l := hId g l
    rw [hEq]
    exact selectedOrdinaryUVSeedWords_planeRowsNeutral P i g.val 0 l
  have hOrd := hOrdinary i g.val κ ρ C
    (hgd.trans_le ((min_le_left ..).trans (min_le_right ..))) hκ
    (hcap'.trans (min_le_right ..)) (hWeight (le_max_right ..))
    (hActivity hθo (le_max_right ..)) hz0 hz1 (seedT g) (seedP g) (hSeed g hg) hNeutral
  refine ⟨by
    simpa only [pow_one, one_div] using nativeW4_ordinaryDepthOne_tendsto_of_ordinaryTrack
      D g.1 κ ρ (seedT g) (seedP g) hOrd, ?_⟩
  let base := Packet7W1SelectedCombinedBase D 1
  let Y := packet7W1SelectedCombinedPlaneSeed D g.val 1 (seedP g)
  obtain ⟨hRel, hIrr⟩ := hMass g hg
  have hY : nativeJetPlaneFamilyMass (base.2.degree 1) κ ρ 1 1 (base.2.directions 1) (Y 1) < ⊤ := by
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact ENNReal.add_lt_top.mpr
      ⟨hIrr.trans_lt ENNReal.ofReal_lt_top, hRel.trans_lt ENNReal.ofReal_lt_top⟩
  have h := hMark i g.val κ C
    (hgd.trans_le ((min_le_left ..).trans (min_le_left ..))) hκ
    (hcap'.trans (min_le_left ..)) (hActivity (zero_lt_one.trans_le hθm) (le_max_left ..))
    hz0 hz1 (seedT g) (seedP g) (hSeed g hg) hY
  have hScale : ((2 : ℝ) ^ (1 : ℕ))⁻¹ = 1/2 := by norm_num
  rw [hScale]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
