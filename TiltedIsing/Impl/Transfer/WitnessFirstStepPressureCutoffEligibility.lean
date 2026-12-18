-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoffBudgets
public import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformChartBudgets
import Mathlib.Tactic

/-! # Full chart eligibility at the quantitative witness cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical Filter Lozenge Dimers RG
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- The explicit pressure cutoff satisfies the original selector's full
chart contract, including the ordinary rooted budgets on a positive
source polydisc (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstStepPressureCutoff_eligibility_of_externalEstimates
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : NormalizedLiquidWeight) (c dcap M b : ℝ)
    (hc : 0 < c) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hplanar : ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ (j : Fin 2) (a : ℝ),
      a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
          M * d ^ (j : ℕ)) :
    WitnessFirstStepChartEligibility family w.toLiquidHoneycombWeights c dcap
      (witnessFirstStepPressureCutoff c dcap M hc hdcap hM w.toLiquidHoneycombWeights) := by
  let v := w.toLiquidHoneycombWeights
  let p := freeDimerPressure v
  have hp : 0 < p := (fatPatternPositivePressure v).2
  let cutoff := witnessFirstStepPressureCutoff c dcap M hc hdcap hM v
  obtain ⟨_, r, Cg, u, L, _, hr, hCg, hu, hL, _, hgram, hord, hfat⟩ :=
    witnessFirstStep_fatCharts_of_uniformExternal {w} isCompact_singleton hparity hexistence
      c p dcap M b hc hp hdcap hM hb
      (fun w' hw' => by rw [Set.mem_singleton_iff.mp hw'])
      (fun w' hw' => by rwa [Set.mem_singleton_iff.mp hw'])
  have hw : w ∈ ({w} : Set NormalizedLiquidWeight) := Set.mem_singleton _
  let a := min r 1
  let ρ := p / 64
  have hρ : 0 < ρ := by positivity
  let L₀ := L * Real.exp ρ
  have hL₀ : 1 ≤ L₀ := by
    simpa [L₀] using mul_le_mul hL (Real.one_le_exp hρ.le) zero_le_one (zero_le_one.trans hL)
  obtain ⟨Kt, hKt, ht⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family L₀ (p / 16) hL₀ (by positivity)
  obtain ⟨Kf, hKf, hf⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope family
    (p / 2) (p / 16) (by positivity) (by positivity) (by linarith)
  obtain ⟨hweights, hprofile, hcap, hsep⟩ :=
    witnessFirstStepPressureCutoff_spec c dcap M hc hdcap hM v
  have hord' T y hy0 hy1 hy2 W B hrep q hq (hqa : q ≤ a) P z :=
    hord w hw T y hy0 hy1 hy2 W B hrep q hq (hqa.trans (min_le_left r 1)) P z
  refine ⟨a, ρ, u, Cg, L, Kt, Kf, hweights, hprofile, lt_min hr one_pos, min_le_right _ _,
    hρ, hL, hu, hCg, hKt, hKf, hsep, hcap, hord', ?_, ?_⟩
  · intro H hH
    obtain ⟨ε₀, R₀, hH⟩ := hfat H hH
    refine ⟨ε₀, R₀, fun ε R hε hR => ?_⟩
    obtain ⟨N, hN⟩ := hH ε R hε hR
    refine ⟨N, fun T hT hsize P hP => ?_⟩
    obtain ⟨ch, hch⟩ := hN w hw T hT hsize P hP
    exact ⟨ch, fun y hy0 hy1 hy2 => (hch y hy0 hy1 hy2).1,
      fun y hy0 hy1 hy2 W B hrep q hq hqa z hz =>
        (hch y hy0 hy1 hy2).2 W B hrep q hq (hqa.trans (min_le_left _ _)) z hz⟩
  let H := max 1 family.shapeConstant
  obtain ⟨ε₀, R₀, hshape⟩ := hfat H (one_pos.trans_le (le_max_left _ _))
  have hε := (tendsto_order.mp family.epsilon_tendsto_zero).2
    (min ε₀.val ρ) (lt_min ε₀.property hρ)
  have hR := family.fatRadius_tendsto_top.eventually_ge_atTop (2 * R₀.val)
  filter_upwards [ht, hf, hε, hR] with β ht hf hε hR
  intro D hβ
  obtain ⟨Nf, hf⟩ := hf hβ
  obtain ⟨Nc, hshape⟩ := hshape ⟨D.epsilon β, D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
    (hε.le.trans (min_le_left _ _)) (by change _ ≤ _ / 2; linarith)
  refine ⟨max Nf Nc, fun ξ hξ => ?_⟩
  obtain ⟨C, hC⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT hN y hy0 hy1 hy2 A hA Γ τ
  have hy (i : Fin 3) : ‖y i‖ = 1 := by fin_cases i <;> simp [hy0, hy1, hy2]
  obtain ⟨W, B, hrep⟩ := hgram w hw T y hy0 hy1 hy2
  have hfatChart (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :=
    hshape w hw T ((D.bounded_shape T hT).trans
      ((family.shapeConstant_bound β hβ).trans (le_max_right _ _)))
      ((le_max_right _ _).trans hN) P
      (C.torus_fat_shape T hT P hP)
  let ch (P : RGTorusPattern T) := if hP : C.torusFatPart T hT P ≠ 0 then
    Classical.choose (hfatChart P hP) else TorusFirstTreesInputChart.ordinary P
  have hchart_mem (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ch P = Classical.choose (hfatChart P hP) := dite_eq_left hP
  have hchart_zero (P : RGTorusPattern T) (hP : ¬ C.torusFatPart T hT P ≠ 0) :
      ch P = TorusFirstTreesInputChart.ordinary P := dite_eq_right hP
  have hdet (P : RGTorusPattern T) : ((ch P).patchMatrix v y).det ≠ 0 := by
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · rw [hchart_mem P hP]
      exact ((Classical.choose_spec (hfatChart P hP)) y hy0 hy1 hy2).1
    · rw [hchart_zero P hP, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  refine ⟨W, B, hrep, ch, hdet, ?_⟩
  intro q hq hqa ordinary thinCoef fatCoef thin fat reserve
  have ho := hord' T y hy0 hy1 hy2 W B hrep q hq hqa
  have hsrc (P : RGTorusPattern T) :
      ‖rgTorusPatternSourceMultiplier P A‖ ≤ Real.exp (ρ * (2 * (rgTorusPatternSize P : ℝ))) := by
    have hs := rgTorusPatternSourceMultiplier_norm_le P A P.val ρ
      (fun e _ => hA e) (fun _ he hne => (hne he).elim)
    rw [Finset.inter_self] at hs
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    change ρ * (P.val.card : ℝ) ≤ ρ * (2 * (P.val.card : ℝ))
    nlinarith [mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) P.val.card)]
  refine ⟨ho, fun root => ⟨?_, ?_⟩⟩
  · apply ht hβ ξ hξ C T hT thin _ root
    intro P
    apply ENNReal.ofReal_le_ofReal
    apply (ho P _).trans
    have htP := (hC T hT v y hy P).1
    rw [rgTorusPatternSupport_card] at htP
    have hsrc' := hsrc P
    rw [show ρ * (2 * (rgTorusPatternSize P : ℝ)) =
      ((2 * rgTorusPatternSize P : ℕ) : ℝ) * ρ by push_cast; ring, Real.exp_nat_mul] at hsrc'
    dsimp [thinCoef, L₀]
    rw [norm_mul, mul_pow, mul_pow]
    calc
      _ ≤ (rgFermionThinRate D β ^ (2 * rgTorusPatternSize P) *
          Real.exp ρ ^ (2 * rgTorusPatternSize P)) * L ^ (2 * rgTorusPatternSize P) :=
        mul_le_mul_of_nonneg_right (mul_le_mul htP hsrc' (norm_nonneg _)
          (pow_nonneg (Real.exp_nonneg _) _))
          (pow_nonneg (zero_le_one.trans hL) _)
      _ = _ := by ac_rfl
  · have hzero (P) (hP : C.torusFatPart T hT P = 0) : fat P = 0 := by
      simp [fat, fatCoef, rgTorusLabelledFatCoefficient, hP, TorusFirstTreesInputChart.activity,
        torusFirstTrees_fatChartEnvelope]
    have hpoint (P : RGTorusPattern T) :
        fat P ≤ ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize P)) := by
      by_cases hP : C.torusFatPart T hT P ≠ 0
      · apply ENNReal.ofReal_le_ofReal
        change (ch P).activity cutoff y q (c * Real.exp q) (fatCoef P) W B ≤ _
        rw [hchart_mem P hP]
        apply ((Classical.choose_spec (hfatChart P hP)) y hy0 hy1 hy2).2 W B hrep q hq
          (hqa.trans (min_le_left _ _))
        have hfP := (hC T hT v y hy P).2
        rw [rgTorusPatternSupport_card] at hfP
        have hbudget : D.epsilon β + ρ ≤ p / 32 := by
          have hs := hε.le.trans (min_le_right ε₀.val ρ)
          change (family.slice β).epsilon β ≤ p / 64 at hs
          change (family.slice β).epsilon β + p / 64 ≤ p / 32
          linarith only [hs]
        dsimp [fatCoef]
        rw [norm_mul]
        refine (mul_le_mul hfP (hsrc P) (norm_nonneg _) (by positivity)).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hbudget (by positivity)
      · rw [hzero P (not_not.mp hP)]
        exact bot_le
    apply (hf ξ hξ C T hT ((le_max_left _ _).trans hN) fat hzero hpoint root).trans_eq
    rw [show -(p / 2 - 2 * (p / 16)) / 4 = -(3 * p / 32) by ring]

/-- With the uniform exterior estimates, one explicit cutoff has a
common radius floor, meets the original chart contract at every weight
in the compact set, and gives the canonical insertion estimate with
its partition unit (§5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstIntegrationCanonicalWithUnit_of_uniformPlanarExterior
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap M b : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
          M * d ^ (j : ℕ)) :
    let cut := witnessFirstStepPressureCutoff c dcap M hc hdcap hM
    (∃ d₀ > 0, ∀ w ∈ K, d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1) ∧
    (∀ w ∈ K, WitnessFirstStepChartEligibility (TemperatureIndexedFamily.constant D)
      w.toLiquidHoneycombWeights c dcap (cut w.toLiquidHoneycombWeights)) ∧
    WitnessFirstIntegrationCanonicalWithUnit D marked K (fun _ _ _ w _ => cut w) c := by
  obtain ⟨p, hp, hpK⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨d₀, hd₀, hfloor, _⟩ :=
    witnessFirstStepPressureCutoff_radiusBounds K hK c p dcap M hc hp hdcap hM hpK
  exact ⟨⟨d₀, hd₀, hfloor⟩,
    fun w hw => witnessFirstStepPressureCutoff_eligibility_of_externalEstimates
      (TemperatureIndexedFamily.constant D) hparity hexistence w c dcap M b hc hdcap hM hb (hplanar w hw),
    witnessFirstIntegrationCanonicalWithUnit_of_uniformExternal D marked K hK hparity hexistence
      c p dcap M b hc hp hdcap hM hb hpK hplanar⟩

end TiltedIsing.Impl.Transfer
