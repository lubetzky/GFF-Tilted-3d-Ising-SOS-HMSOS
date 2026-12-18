-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthOneCorner
public import TiltedIsing.Impl.Reference.W4CornerIncoming
import TiltedIsing.Impl.Reference.PositionOrdinaryVacuumStep
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import Mathlib.Tactic

/-! # The actual marked depth-one corner budget from the selected seed data -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual marked UV words share the W4 incoming plane limit and
satisfy the corner estimate on the centered shell at depth one. -/
theorem selectedNativeW4_actualDepthOne_cornerBudget_of_seedData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ : ℝ, 1 ≤ θ ∧ 1 ≤ Γ ∧
    ∀ ρ : ℝ, 20 * Real.sqrt Γ ≤ ρ →
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ C : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T L := c/2*L
      let base := Packet7W1SelectedCombinedBase D 1
      let labels := base.2
      ‖g‖ < d → 0 < κ → κ ≤ κ₀ → C * ‖g‖ < 1/(8*θ) →
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → ‖nativeStepRatio D g 1‖ ≤ 1/201 →
      ∀ (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      Packet7W1SelectedOrdinarySeedData P i κ ρ C g seedT seedP →
      let Y := packet7W1SelectedCombinedPlaneSeed D g 1 seedP
      nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (Y 1) < ⊤ →
      ∃ (μ : ℝ → ∀ l : NativeUVMarkedIndex,
            VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) (B : ℝ≥0∞), B < ⊤ ∧
        let Uactual L := nativeW4CombinedActualUVSeed D g (seedT L) (μ L)
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1
          (labels.directions 1) (Uactual L 1 - Y 1)) atTop (𝓝 0) ∧
        ∀ᶠ L : {L : ℝ // 0 < L} in comap Subtype.val atTop,
          haveI : Fact (0 < T L.val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
          haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * T L.val) := ⟨by simpa using Fact.out (p := 0 < T L.val)⟩
          haveI : Fact (0 < (1/2 : ℝ) * T L.val) := ⟨mul_pos (by norm_num) Fact.out⟩
          let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
          let rows := nativePositionColumnRowsT labels D g 1 0 L.val (Uactual L.val)
            (nativeCalibratedInsertion D g 1 L.val 0)
          let mass l := nativeJetMass (T L.val) κ ρ (1/2) (1/2) (next.directions 1 l) (rows 1 l)
          let N := ∑' l : {l // ∀ a : NativePositionLocalLabel 1, l ≠ .contact a}, mass l.val
          N ≤ B ∧
            (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L.val * (1/2))))) * N := by
  obtain ⟨θc, Γc, κc, dc, hθc, hΓc, hκc, hdc, hCorner⟩ :=
    selectedNativeW4DepthOne_cornerBudget_of_incoming P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVac⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_receivingComparison P
  let θ := max 1 (max θc θv)
  let Γ := max Γc Γv
  have hΓ : 1 ≤ Γ := hΓc.trans (le_max_left ..)
  have hθ (a : ℝ) (ha : a ∈ ({θc, θv} : Set ℝ)) : a ≤ θ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h | h <;> subst a <;> simp [θ]
  refine ⟨θ, Γ, le_max_left .., hΓ, ?_⟩
  intro ρ hρ
  have hρ₁ : 1 ≤ ρ := calc
    1 ≤ 20 * 1 := by norm_num
    _ ≤ 20 * Real.sqrt Γ := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hΓ) (by norm_num)
    _ ≤ ρ := hρ
  have hWeight {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  obtain ⟨κu, du, hκu, hdu, hUV⟩ := selectedNativeW4ActualMarkedSeed_of_uv P ρ hρ₁
  let cap := min κu κc
  let d := min du (min dc dv)
  refine ⟨cap, d, lt_min hκu hκc,
    lt_min hdu (lt_min hdc hdv), ?_⟩
  intro i g κ C D c T base labels hg hκ hcap hSmall hz₀ hz₁ seedT seedP hSeed Y hY
  as_aux_lemma =>
    have hR : ((2 : ℝ)^(0 : ℕ))⁻¹ = 1 := by norm_num
    have hDir : ∀ m l k, (labels.directions m l k).length ≤ 2 := by
      intro m
      fin_cases m <;> intro l k <;> change ([] : List (Fin 2)).length ≤ 2 <;> decide
    obtain ⟨μ, hMark, hReads⟩ := hUV i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_left ..))) 1
    let Uactual L := nativeW4CombinedActualUVSeed D g (seedT L) (μ L)
    have hCmpActual : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L)
        κ ρ 1 1 (labels.directions 1) (Uactual L 1 - Y 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMark (fun _ => bot_le) ?_
      intro L
      exact nativeJetFamilyMassAt_mono_spatial (m := 1) (labels.degree 1) (fun _ => ⟨.inr 0⟩)
        (T L) (hcap.trans (min_le_left ..)) ρ 1 1 (labels.directions 1) (Uactual L 1 - Y 1)
    let e := 1/(8*θ)
    let B := nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (Y 1) + 1
    have hB : B < ⊤ := ENNReal.add_lt_top.mpr ⟨hY, ENNReal.one_lt_top⟩
    have he : 0 < e := by dsimp [e]; positivity
    have hCap (a : ℝ) (ha : 0 < a) (haθ : a ≤ θ) : a*e ≤ 1/2 := by
      rw [show a * e = a / (8*θ) by simp only [e, mul_one_div]]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hMarkBound := nativeJetFamilyMassAt_price_eventually_le_of_comparison (m := 1) (labels.degree 1)
      (labels.even 1) (fun _ => ⟨.inr 0⟩) (labels.directions 1)
      T κ ρ ρ 1 hκ.le (zero_le_one.trans hρ₁) le_rfl (fun L => Uactual L 1) (Y 1)
      hCmpActual 1 (by simp)
    have hGuards := hVac i g 0 (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
      (hz₀.trans (by norm_num)) κ ρ hκ.le ((show 16 * Real.sqrt Γv ≤ 20 * Real.sqrt Γv by
        gcongr <;> norm_num).trans (hWeight (by dsimp [Γ]; simp)))
      nativePositionOrdinaryTrackSeedLabels.2 seedT seedP (fun _ _ => by
        change ([] : List (Fin 2)).length ≤ 2
        decide)
      (by
        filter_upwards [hSeed.1] with L hL
        intro hT read hRead
        simpa only [nativePositionTorusTrackRow, nativePositionTrackLabels, nativePositionTorusTrackTarget,
          ite_eq_left rfl, if_true, id_eq, Nat.zero_add] using
          hL hT 0 read hRead)
      (Eventually.of_forall fun _ _ hk => (Nat.not_lt_zero _ hk).elim)
      (by simpa only [hR] using hSeed.2.2.2)
      (by
        rw [hR]
        exact hSeed.2.2.1.trans (ENNReal.ofReal_le_ofReal (hSmall.le.trans
          (one_div_le_one_div_of_le (by positivity) (by gcongr; exact hθ θv (by simp))))))
    obtain ⟨K, hK, hCorner⟩ := hCorner κ ρ e hκ (hcap.trans (by dsimp [cap]; simp))
      (zero_lt_one.trans_le hρ₁) (hWeight (le_max_left ..)) he.le (hCap θc hθc (hθ θc (by simp)))
    have hCorner' := hCorner i g 1 (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) hz₀ hz₁
      labels Uactual hDir B hB
    have hBudget := hCorner' (by
      as_aux_lemma =>
        have hUVReads := nativeW4CombinedActualUVSeed_hasSum_maskedCoord P i g κ ρ C seedT seedP μ hSeed
          (by
            filter_upwards [hReads] with L hL
            intro inst
            exact hL (pos_of_mul_pos_right inst.out (half_pos (packet7InitialRadius_pos D)).le))
        filter_upwards [hUVReads,
          hSeed.2.1, hMarkBound, hGuards] with L hReadsL hOrdL hMarkL hGuardL
        intro hTL
        have hPos : 0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L := hTL.out
        have hPos₁ : 0 < (1 : ℝ) * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) :=
          by simpa only [one_mul] using hPos
        let : Fact (0 < (1 : ℝ) * T L) := ⟨hPos₁⟩
        obtain ⟨H, hH, hRead⟩ := hReadsL
        simp only [nativeJetFamilyMassAt, dite_eq_left hPos₁] at hOrdL
        have hT₁ : 0 < (1 : ℝ) * T L := hPos₁
        simp only [nativeJetFamilyMassAt, dite_eq_left hT₁] at hMarkL
        refine ⟨H, hH, ?_, hMarkL, hGuardL.1, hGuardL.2.1, hRead⟩
        change nativeJetFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (T L) κ ρ 1 1 (nativePositionOrdinaryTrackSeedLabels.2.directions 0) (seedT L 0) ≤
          ENNReal.ofReal e
        exact hOrdL.trans (ENNReal.ofReal_le_ofReal hSmall.le))
    exact ⟨μ, K*B, ENNReal.mul_lt_top hK hB, hCmpActual, hBudget⟩

end TiltedIsing.Impl.Reference.Packet7R1
