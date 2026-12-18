-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyPressureCutoff
public import TiltedIsing.Impl.RG.TorusFirstTreesChartSeries
import Mathlib.Tactic

/-! # Compact uniformity for the ordinary torus charts -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Dimers Lozenge Grassmann Transfer
open scoped ENNReal Topology

private theorem labelledCoefficient_bounds_of_split {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ) :
      (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (P : RGTorusPattern T),
        ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P‖ ≤
          rgFermionThinRate D β ^ (rgTorusPatternSupport P).card ∧
        ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P‖ ≤
          Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ))) := by
  classical
  intro T hT w y hy P
  constructor
  · rw [rgTorusLabelledThinCoefficient, norm_mul]
    have hcoeff : |C.torusThinPart T hT P| ≤
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
          (rgTorusPatternSize P : ℝ)) := by
      simpa [rgSplitCutoff] using C.torus_thin_bound T hT P
    have hprod := rgBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hrate :
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
          (rgTorusPatternSize P : ℝ)) =
          rgFermionThinRate D β ^ (rgTorusPatternSupport P).card := by
      rw [rgTorusPatternSupport_card]
      calc
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgTorusPatternSize P : ℝ)) =
            Real.exp (((2 * rgTorusPatternSize P : ℕ) : ℝ) *
              (-D.c₀ * Real.rpow β (2 / 5) / 2)) := by
                congr 1
                push_cast
                ring
        _ = Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2) ^
            (2 * rgTorusPatternSize P) := by rw [Real.exp_nat_mul]
        _ = rgFermionThinRate D β ^ (2 * rgTorusPatternSize P) := by
          simp [rgFermionThinRate]
    have hcoeff' :
        ‖((C.torusThinPart T hT P : ℝ) : ℂ)‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
            (rgTorusPatternSize P : ℝ)) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    calc
      ‖((C.torusThinPart T hT P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
            (rgTorusPatternSize P : ℝ)) * 1 :=
        mul_le_mul hcoeff' hprod (norm_nonneg _) (by positivity)
      _ = rgFermionThinRate D β ^ (rgTorusPatternSupport P).card := by
        rw [hrate]
        simp
  · rw [rgTorusLabelledFatCoefficient, norm_mul]
    have hcoeff := C.torus_fat_bound T hT P
    have hprod := rgBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hsize : (rgTorusPatternSize P : ℝ) ≤
        ((rgTorusPatternSupport P).card : ℝ) := by
      rw [rgTorusPatternSupport_card]
      simpa [Nat.mul_comm] using
        (show (rgTorusPatternSize P : ℝ) ≤
            ((rgTorusPatternSize P * 2 : ℕ) : ℝ) by
          exact_mod_cast (Nat.le_mul_of_pos_right (rgTorusPatternSize P)
            (by norm_num : 0 < 2)))
    have heps := D.epsilon_pos β hβ
    have hcoeff' :
        ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ ≤
          D.torusFatEnvelope β ξ T hT P := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    have hnonneg : 0 ≤ D.torusFatEnvelope β ξ T hT P :=
      (D.torus_envelopes_nonneg β hβ ξ hξ T hT P).2
    have hfactorNonneg : 0 ≤
        ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ := norm_nonneg _
    calc
      ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ ≤
          D.torusFatEnvelope β ξ T hT P * 1 :=
        mul_le_mul hcoeff' hprod hfactorNonneg hnonneg
      _ ≤ Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ)) := by
        have henv := D.torus_fat_envelope β hβ ξ hξ T hT P
        calc
          D.torusFatEnvelope β ξ T hT P * 1 =
              D.torusFatEnvelope β ξ T hT P := by ring
          _ ≤ Real.exp (D.epsilon β * (rgTorusPatternSize P : ℝ)) := henv
          _ ≤ Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsize (le_of_lt heps))

/-- Uniform chart and tree-node budgets for the exterior pressure cutoff.
The source disc charges the interaction through its source multiplier.
The thin count and fat entropy are estimated at a common pressure floor
on the actual indexed slices (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem generalFamilyCompactOrdinaryCharts_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    let cut := generalFamilyPressureCutoff c d hc hd
    ∃ p r rRow G ρ₀ L Kt Kf : ℝ, 0 < p ∧ 0 < r ∧ 0 < rRow ∧ 0 < G ∧
      0 < ρ₀ ∧ 1 ≤ L ∧ 0 < Kt ∧ 0 < Kf ∧ (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      (∀ w ∈ K, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (s : ℝ), 0 ≤ s → s ≤ rRow →
        ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
            (torusFirstStepActualFastPhysicalValue (cut w.toLiquidHoneycombWeights).cutoff y)
            root z) ≤ ENNReal.ofReal G) ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ w ∈ K, ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
        ∀ q : ℝ, 0 ≤ q → q ≤ r →
          let v := w.toLiquidHoneycombWeights
          let cutoff := cut v
          let C := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ hξ)
          ∃ Cg u W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff
            (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B ∧
          ∃ fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
            (∀ P, ((fatChart P).patchMatrix v y).det ≠ 0) ∧
            let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
            let thinCoef P := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C v y P *
              rgTorusPatternSourceMultiplier P A
            let fatCoef P := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C v y P *
              rgTorusPatternSourceMultiplier P A
            let thin P := ENNReal.ofReal ((ordinary P).activity cutoff y q (c * Real.exp q) (thinCoef P) W B)
            let fat P := ENNReal.ofReal ((fatChart P).activity cutoff y q (c * Real.exp q) (fatCoef P) W B)
            (∀ (P : RGTorusPattern T) (z : ℂ), (ordinary P).activity cutoff y q
              (c * Real.exp q) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P)) ∧
            (∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
              (∑' P, if root ∈ rgTorusPatternSupport P then
                thin P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16))
                  (rgTorusPatternSupport P) else 0) ≤
                ENNReal.ofReal (Kt * Real.exp (-family.c₀ * Real.rpow β (2/5))) ∧
              (∑' P, if root ∈ rgTorusPatternSupport P then
                fat P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16))
                  (rgTorusPatternSupport P) else 0) ≤
                ENNReal.ofReal (Kf * Real.exp (-(3*p/32)*D.fatSize β))) := by
  intro cut
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  obtain ⟨hpExt, hbExt, hplanar⟩ := exterior.choose_spec.choose_spec
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨d₀, r, Cg, u, L, hd₀, hr, _, _, hL, hdCut, hgram, hord, hfat⟩ :=
    witnessFirstStep_fatCharts_of_uniformExternal K hK hparity hexistence c p d
      exterior.choose exterior.choose_spec.choose hc hp hd hpExt hbExt hpressure (fun w _ => hplanar w.toLiquidHoneycombWeights)
  let ρ₀ := p / 64
  have hρ₀ : 0 < ρ₀ := by positivity
  let L₀ := L * Real.exp ρ₀
  have hL₀ : 1 ≤ L₀ := by
    simpa [L₀] using mul_le_mul hL (Real.one_le_exp hρ₀.le) zero_le_one (zero_le_one.trans hL)
  obtain ⟨Kt, hKt, ht⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family L₀ (p / 16) hL₀ (by positivity)
  obtain ⟨Kf, hKf, hf⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope family
    (p / 2) (p / 16) (by positivity) (by positivity) (by linarith)
  obtain ⟨aRow,G,haRow,hG,hrow⟩ := witnessFirstStep_fastRows_uniform K hK d₀ hd₀
  refine ⟨p,r,aRow,G,ρ₀,L,Kt,Kf,hp,hr,haRow,hG,hρ₀,hL,hKt,hKf,hpressure,?_,?_⟩
  · intro w hw T y s hs hsr root
    exact hrow w hw (cut w.toLiquidHoneycombWeights) rfl (hdCut w hw) rfl T y s hs hsr root
  let H := max 1 family.shapeConstant
  obtain ⟨ε₀, R₀, hshape⟩ := hfat H (one_pos.trans_le (le_max_left _ _))
  have hε := (tendsto_order.mp family.epsilon_tendsto_zero).2
    (min ε₀.val ρ₀) (lt_min ε₀.property hρ₀)
  have hR := family.fatRadius_tendsto_top.eventually_ge_atTop (2 * R₀.val)
  filter_upwards [ht, hf, hε, hR] with β ht hf hε hR
  intro D hβ
  obtain ⟨Nf, hf⟩ := hf hβ
  obtain ⟨Nc, hshape⟩ := hshape ⟨D.epsilon β, D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
    (hε.le.trans (min_le_left _ _)) (by change _ ≤ _ / 2; linarith)
  refine ⟨max Nf Nc, ?_⟩
  intro ξ hξ T hT hN w hw y hy0 hy1 hy2 A hA q hq hqr
  let v := w.toLiquidHoneycombWeights
  let cutoff := cut v
  let C := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ hξ)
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
  refine ⟨Cg, u, W, B, hrep, ch, hdet, ?_⟩
  intro ordinary thinCoef fatCoef thin fat
  have ho := hord w hw T y hy0 hy1 hy2 W B hrep q hq hqr
  have hsrc (P : RGTorusPattern T) :
      ‖rgTorusPatternSourceMultiplier P A‖ ≤ Real.exp (ρ₀ * (2 * (rgTorusPatternSize P : ℝ))) := by
    have hs := rgTorusPatternSourceMultiplier_norm_le P A P.val ρ₀
      (fun e _ => hA e) (fun _ he hne => (hne he).elim)
    rw [Finset.inter_self] at hs
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    change ρ₀ * (P.val.card : ℝ) ≤ ρ₀ * (2 * (P.val.card : ℝ))
    nlinarith [mul_nonneg hρ₀.le (Nat.cast_nonneg (α := ℝ) P.val.card)]
  refine ⟨ho, fun root => ⟨?_, ?_⟩⟩
  · apply ht hβ ξ hξ C T hT thin _ root
    intro P
    apply ENNReal.ofReal_le_ofReal
    apply (ho P _).trans
    have htP := (labelledCoefficient_bounds_of_split D β hβ ξ hξ C T hT v y hy P).1
    rw [rgTorusPatternSupport_card] at htP
    have hsrc' := hsrc P
    rw [show ρ₀ * (2 * (rgTorusPatternSize P : ℝ)) =
      ((2 * rgTorusPatternSize P : ℕ) : ℝ) * ρ₀ by push_cast; ring, Real.exp_nat_mul] at hsrc'
    dsimp [thinCoef, L₀]
    rw [norm_mul, mul_pow, mul_pow]
    calc
      _ ≤ (rgFermionThinRate D β ^ (2 * rgTorusPatternSize P) *
          Real.exp ρ₀ ^ (2 * rgTorusPatternSize P)) * L ^ (2 * rgTorusPatternSize P) :=
        mul_le_mul_of_nonneg_right (mul_le_mul htP hsrc' (norm_nonneg _)
          (pow_nonneg (Real.exp_nonneg _) _))
          (pow_nonneg (zero_le_one.trans hL) _)
      _ = _ := by ac_rfl
  · have hzero (P) (hP : C.torusFatPart T hT P = 0) : fat P = 0 := by
      change ENNReal.ofReal ((ch P).activity cutoff y q (c * Real.exp q)
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C v y P *
          rgTorusPatternSourceMultiplier P A) W B) = 0
      simp [rgTorusLabelledFatCoefficient, hP, TorusFirstTreesInputChart.activity,
        torusFirstTrees_fatChartEnvelope]
    have hpoint (P : RGTorusPattern T) :
        fat P ≤ ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize P)) := by
      by_cases hP : C.torusFatPart T hT P ≠ 0
      · apply ENNReal.ofReal_le_ofReal
        change (ch P).activity cutoff y q (c * Real.exp q) (fatCoef P) W B ≤ _
        rw [hchart_mem P hP]
        refine (((Classical.choose_spec (hfatChart P hP)) y hy0 hy1 hy2).2 W B hrep q hq
          hqr (fatCoef P) ?_).trans ?_
        · have hfP := (labelledCoefficient_bounds_of_split D β hβ ξ hξ C T hT v y hy P).2
          rw [rgTorusPatternSupport_card] at hfP
          have hbudget : D.epsilon β + ρ₀ ≤ freeDimerPressure v / 32 := by
            have hs := hε.le.trans (min_le_right ε₀.val ρ₀)
            have hpv := hpressure w hw
            change D.epsilon β ≤ ρ₀ at hs
            dsimp only [ρ₀] at hs ⊢
            linarith
          dsimp [fatCoef]
          rw [norm_mul]
          refine (mul_le_mul hfP (hsrc P) (norm_nonneg _) (by positivity)).trans ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right hbudget (by positivity)
        · apply Real.exp_le_exp.mpr
          have hpv := hpressure w hw
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      · rw [hzero P (not_not.mp hP)]
        exact bot_le
    apply (hf ξ hξ C T hT ((le_max_left _ _).trans hN) fat hzero hpoint root).trans_eq
    rw [show -(p / 2 - 2 * (p / 16)) / 4 = -(3 * p / 32) by ring]

end TiltedIsing.Impl.RG.Weak51

