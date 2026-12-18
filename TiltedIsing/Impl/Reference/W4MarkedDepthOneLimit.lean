-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4ActualDepthOneBudget
public import TiltedIsing.Impl.Reference.W4CenteredColumnTransport
public import TiltedIsing.Impl.Reference.W4CenteredColumnMass
import TiltedIsing.Impl.Reference.NativeMarkedNoncontactComparison
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # The centered marked shell limit at depth one -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem massAt_tendsto_trans
    {I : Type*} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (T : ℝ → ℝ) (κ ρ r : ℝ)
    (U V W : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hUV : Tendsto (fun L => nativeJetFamilyMassAt (m := 1) f (T L) κ ρ r r dirs
      (U L - V L)) atTop (𝓝 0))
    (hVW : Tendsto (fun L => nativeJetFamilyMassAt (m := 1) f (T L) κ ρ r r dirs
      (V L - W L)) atTop (𝓝 0)) :
    Tendsto (fun L => nativeJetFamilyMassAt (m := 1) f (T L) κ ρ r r dirs
      (U L - W L)) atTop (𝓝 0) := by
  have hSum := hUV.add hVW
  rw [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => bot_le) fun L => ?_
  unfold nativeJetFamilyMassAt
  by_cases hT : 0 < r * T L
  · letI : Fact (0 < r * T L) := ⟨hT⟩
    simp only [dite_eq_left hT]
    exact nativeJetFamilyMass_sub_le f (T L) κ ρ r r dirs (U L) (V L) (W L)
  · simp only [dite_eq_right hT, add_zero, le_rfl]

/-- The marked depth-one limit for W4's torus and plane words. The proof
uses the exact period-dependent UV reads for the corner atoms and then
returns to W4's fixed marked input at the same calibrated insertion. -/
theorem selectedNativeW4_markedDepthOne_tendsto_of_seedData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ : ℝ, 1 ≤ θ ∧ 1 ≤ Γ ∧
    ∀ ρ : ℝ, 20 * Real.sqrt Γ ≤ ρ →
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ C : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let base := Packet7W1SelectedCombinedBase D 1
      let labels := base.2
      ‖g‖ < d → 0 < κ → κ ≤ κ₀ → C * ‖g‖ < 1/(8*θ) →
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → ‖nativeStepRatio D g 1‖ ≤ 1/201 →
      ∀ (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      Packet7W1SelectedOrdinarySeedData P i κ ρ C g seedT seedP →
      let Y := packet7W1SelectedCombinedPlaneSeed D g 1 seedP
      nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (Y 1) < ⊤ →
      let U := packet7W1SelectedCombinedTorusSeed D g 1 seedT
      let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let x (L : ℝ) := nativeCalibratedInsertion D g 1 L 0
      let centered (L : ℝ) : NativePositionWords next :=
        if hT : 0 < T L then
          haveI : Fact (0 < T L) := ⟨hT⟩
          haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * T L) := ⟨by simpa using hT⟩
          nativePositionColumnRowsT labels D g 1 0 L (U L) (x L)
        else 0
      let plane : NativePositionWords next :=
        nativePositionShellRowsP labels nativePositionLocalWordLabels D g 0 Y
          (Fin.cases (nativePositionPrescribedContacts D g 1 1 0) (fun _ _ => 0))
      let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
      Tendsto (fun L => nativeJetFamilyMassAt (next.degree 1) (T L) κ ρ (1/2) (1/2)
        (next.directions 1) (b₀ • centered L 1 - b₀ • plane 1)) atTop (𝓝 0) := by
  obtain ⟨θa, Γa, hθa, hΓa, hActualBudget⟩ :=
    selectedNativeW4_actualDepthOne_cornerBudget_of_seedData P
  obtain ⟨θn, Γn, κn, hθn, hΓn, hκn, hNon⟩ :=
    selectedPositionMarkedNoncontactShell_tendsto_of_incomingComparison P
  obtain ⟨θl, Γl, κl, hθl, hΓl, hκl, hLip⟩ :=
    selectedPositionCenteredColumn_difference_tendsto_of_sectorLimits P
  let θ := max θa (max θn θl)
  let Γ := max Γa (max Γn Γl)
  have hΓ : 1 ≤ Γ := hΓa.trans (le_max_left ..)
  have hθ : 1 ≤ θ := hθa.trans (le_max_left ..)
  have hθn' : θn ≤ θ := (le_max_left ..).trans (le_max_right ..)
  have hθl' : θl ≤ θ := (le_max_right ..).trans (le_max_right ..)
  refine ⟨θ, Γ, hθ, hΓ, ?_⟩
  intro ρ hρ
  have hρ₁ : 1 ≤ ρ := calc
    1 ≤ 20 * 1 := by norm_num
    _ ≤ 20 * Real.sqrt Γ := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hΓ) (by norm_num)
    _ ≤ ρ := hρ
  have hWeight {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  obtain ⟨κa, d, hκa, hd, hBudgetAt⟩ := hActualBudget ρ (hWeight (le_max_left ..))
  let cap := min κa (min κn κl)
  refine ⟨cap, d, lt_min hκa (lt_min hκn hκl), hd, ?_⟩
  intro i g κ C D c T base labels hg hκ hcap hSmall hz₀ hz₁ seedT seedP hSeed Y hY U next x centered plane b₀
  have hR : ((2 : ℝ)^(0 : ℕ))⁻¹ = 1 := by norm_num
  have hDir : ∀ m l k, (labels.directions m l k).length ≤ 2 := by
    intro m
    fin_cases m <;> intro l k <;> change ([] : List (Fin 2)).length ≤ 2 <;> decide
  have hIn := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz₀).trans
    (by norm_num : (201 : ℝ)/200 ≤ 17/16)
  have hOut := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 1 hz₁).trans
    (by norm_num : (201 : ℝ)/200 ≤ 17/16)
  have hζ := nativeDivisor_ne_zero_of_stepRatio_le D g 1 (hz₁.trans (by norm_num))
  have hSmallA : C * ‖g‖ < 1/(8*θa) :=
    hSmall.trans_le (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))
  obtain ⟨μ, B, hB, hCmpMark, hBudget⟩ := hBudgetAt i g κ C hg hκ
    (hcap.trans (min_le_left ..)) hSmallA hz₀ hz₁ seedT seedP hSeed hY
  let Uactual (L : ℝ) := nativeW4CombinedActualUVSeed D g (seedT L) (μ L)
  let v : NativePositionPlaneWords labels κ ρ (((2 : ℝ)^0)⁻¹) :=
    Fin.cases ⟨Y 0, by
      rw [hR]
      exact hSeed.2.2.1.trans_lt ENNReal.ofReal_lt_top⟩ (fun m => by
      have hm : m = 0 := Fin.eq_zero m
      subst m
      refine ⟨Y 1, ?_⟩
      change nativeJetPlaneFamilyMass (labels.degree 1) κ ρ _ _ (labels.directions 1) (Y 1) < ⊤
      rw [hR]
      exact hY)
  have hv (m : Fin 2) : (v m).val = Y m := by fin_cases m <;> rfl
  have hCmpActual (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
      κ ρ 1 1 (labels.directions m) (Uactual L m - (v m).val)) atTop (𝓝 0) := by
    as_aux_lemma =>
      fin_cases m
      · exact hSeed.2.2.2
      · exact hCmpMark
  have hCmpFixed (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
      κ ρ 1 1 (labels.directions m) (U L m - (v m).val)) atTop (𝓝 0) := by
    as_aux_lemma =>
      fin_cases m
      · exact hSeed.2.2.2
      · apply tendsto_const_nhds.congr
        intro L
        change 0 = nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1 (labels.directions 1) (Y 1 - Y 1)
        rw [sub_self]
        unfold nativeJetFamilyMassAt
        split <;> simp [nativeJetFamilyMass, nativeJetMass]
  have hOrd {a : ℝ} (ha : 0 < a) (haθ : a ≤ θ) :
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ 1 1 (labels.directions 0) (v 0).val).toReal
        < 1/(4*a) := by
    refine lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSeed.2.2.1) ?_
    rw [ENNReal.toReal_ofReal']
    exact max_lt (hSmall.trans_le (one_div_le_one_div_of_le (by positivity)
      (by gcongr; linarith))) (by positivity)
  obtain ⟨packed, hPacked, hPair⟩ := nativePositionWords_comparison_of_sector_limits
    labels T κ ρ (((2 : ℝ)^0)⁻¹) hκ.le (zero_le_one.trans hρ₁) Uactual v
    (by simpa only [hR] using hCmpActual)
  have hRaw := hNon i g 0 (hz₀.trans (by norm_num)) hζ hIn hOut κ ρ hκ
    (hcap.trans (by dsimp [cap]; simp)) (hWeight (by dsimp [Γ]; simp)) labels hDir packed
    v hκ.le (by simpa only [hR] using hOrd hθn hθn') hPair
  have hIdx : Tendsto (Subtype.val : {L : ℝ // 0 < L} → ℝ) (comap Subtype.val atTop) atTop :=
    tendsto_comap
  have hActual := nativePositionCenteredColumn_massAt_tendsto_of_noncontactComparison labels D g 1 0
    Uactual Y x κ ρ b₀ hB.ne
    (by simpa only [hR] using hBudget) (by
      as_aux_lemma =>
        refine hRaw.congr' ?_
        filter_upwards [hIdx.eventually hPacked] with L hL
        rw [show (fun m => (packed L.val m).val) = Uactual L.val from funext hL,
          show (fun m => (v m).val) = Y from funext hv]
        rfl)
  have hDiff := hLip i g 1 0 (hz₀.trans (by norm_num)) hζ hIn hOut κ ρ hκ
    (hcap.trans (by dsimp [cap]; simp)) (hWeight (by dsimp [Γ]; simp)) labels hDir U Uactual
    v (by simpa only [hR] using hOrd hθl hθl')
    (by simpa only [hR] using hCmpFixed) (by simpa only [hR] using hCmpActual) x b₀
  let r := ((2 : ℝ)^0)⁻¹ / 2
  let actual (L : ℝ) : NativePositionWords next := if hT : 0 < T L then
    haveI : Fact (0 < T L) := ⟨hT⟩
    haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * T L) := ⟨by simpa only [hR, one_mul] using hT⟩
    nativePositionColumnRowsT labels D g 1 0 L (Uactual L) (x L)
    else 0
  let plane₁ := nativePositionShellRowsP labels nativePositionLocalWordLabels D g 0 Y (fun _ _ => 0) 1
  have hPlane : plane₁ = plane 1 := by
    funext l
    cases l <;> rfl
  let M (L : ℝ) := nativeJetFamilyMassAt (m := 1) (next.degree 1) (T L) κ ρ r r
    (next.directions 1)
  have hA : Tendsto (fun L => M L (b₀ • actual L 1 - b₀ • plane₁)) atTop (𝓝 0) := hActual
  have hD : Tendsto (fun L => M L (b₀ • centered L 1 - b₀ • actual L 1)) atTop (𝓝 0) := by
    refine hDiff.congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop (half_pos (packet7InitialRadius_pos D))).eventually_gt_atTop 0]
      with L hL
    have hT : 0 < T L := hL
    have hT' : 0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L := hL
    simp only [M, centered, actual, dite_eq_left hT, dite_eq_left hT']
    rfl
  have hLim := massAt_tendsto_trans (next.degree 1) (next.directions 1) T κ ρ r
    (fun L => b₀ • centered L 1) (fun L => b₀ • actual L 1) (fun _ => b₀ • plane₁) hD hA
  simpa only [r, hR, hPlane] using hLim

end TiltedIsing.Impl.Reference.Packet7R1
