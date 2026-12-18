-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationUniform
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformFatCharts
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformFastRows
import TiltedIsing.Impl.Transfer.WitnessMarkedFatThresholds
import Mathlib.Tactic

/-! # Common chart and row bounds at the quantitative cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter Lozenge Dimers RG
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Common row and chart budgets for a prescribed cutoff with a lower radius
floor and an upper pressure margin (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstStep_chartBudgets_of_radiusBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (cut : LiquidHoneycombWeights → TorusFirstStepCutoff)
    (c p M b d₀ : ℝ) (hc : 0 < c) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b) (hd₀ : 0 < d₀)
    (hcut : ∀ w ∈ K, d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1)
    (hcutWeights : ∀ w ∈ K, (cut w.toLiquidHoneycombWeights).cutoff.weights =
      w.toLiquidHoneycombWeights)
    (hprofile : ∀ w ∈ K, (cut w.toLiquidHoneycombWeights).profile = firstParametersProfile)
    (hmargin : ∀ w ∈ K, c * Real.exp 1 * (3 * Real.exp 1 * M) *
      Real.sqrt (cut w.toLiquidHoneycombWeights).cutoff.d.1 ≤
        freeDimerPressure w.toLiquidHoneycombWeights / 32)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    ∃ r G L K₀ b₀ : ℝ,
      0 < r ∧ 0 < G ∧ 1 ≤ L ∧ 0 < K₀ ∧ 0 < b₀ ∧
      let cutOf : RgCutoffFamily Ξ := fun _ _ _ w _ => cut w
      (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
        w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
            (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y)
            x z) ≤ ENNReal.ofReal G) ∧
      WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀ := by
  obtain ⟨rChart, Cg, u, L, hrChart, hCg, hu, hL, hgram, hord, hfat⟩ :=
    witnessFirstStep_fatCharts_of_radiusBounds K hK hparity hexistence cut c p M b d₀
      hc hp hM hb hd₀ hcut hcutWeights hprofile hmargin hpressure hplanar
  obtain ⟨rRow,G,hrRow,hG,hrow⟩ := witnessFirstStep_fastRows_uniform K hK d₀ hd₀
  let r := min rChart rRow
  let family := TemperatureIndexedFamily.constant D
  let vmax := Real.log 2 / 16
  have hvmax : 0 ≤ vmax := by dsimp [vmax]; positivity
  obtain ⟨Kt,hKt,htBudget⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family L vmax hL hvmax
  obtain ⟨Kf,hKf,hfBudget⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope family
    (3*p/8) 0 (by positivity) le_rfl (by linarith)
  let b₀ := min D.c₀ ((3*p/32)*D.c₀)
  have hb₀ : 0 < b₀ := lt_min D.c₀_pos (mul_pos (by positivity) D.c₀_pos)
  refine ⟨r,G,L,Kt+Kf,b₀,lt_min hrChart hrRow,hG,hL,by positivity,hb₀,?_,?_⟩
  · intro β ξ T w hw y hy s hs hsr x
    exact hrow w hw (cut w.toLiquidHoneycombWeights) (hcutWeights w hw) (hcut w hw) (hprofile w hw)
      T y s hs
      (hsr.trans (min_le_right _ _)) x
  unfold WitnessUniformTorusChartBudgets
  obtain ⟨ε₀,R₀,hshape⟩ := hfat D.shapeConstant D.shapeConstant_pos
  have hε := (tendsto_order.1 D.epsilon_tendsto_zero).2 (min ε₀.1 (p/32))
    (lt_min ε₀.2 (by positivity))
  have hR := D.fatRadius_tendsto_top.eventually_ge_atTop (2*R₀.1)
  have hmFat := witnessMarkedFatness_eventually D marked ε₀.1 R₀.1 ε₀.2
  filter_upwards [hε,hR,hmFat,htBudget,hfBudget,eventually_ge_atTop (1:ℝ)] with
    β hε hR hmFat htBudget hfBudget hβ₁
  intro hβ
  have hεOrd : D.epsilon β ≤ ε₀.1 := hε.le.trans (min_le_left _ _)
  have hεCoef : D.epsilon β ≤ p/32 := hε.le.trans (min_le_right _ _)
  obtain ⟨No,ho⟩ := hshape ⟨D.epsilon β,D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2,div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩ hεOrd (by dsimp; linarith)
  obtain ⟨Nm,hm⟩ := hshape ⟨marked.epsilonMarked β,marked.epsilonMarked_pos β hβ⟩
    ⟨marked.markedRadius β,marked.markedRadius_pos β hβ⟩ hmFat.1 hmFat.2
  obtain ⟨Nf,hfBudget⟩ := hfBudget hβ
  refine ⟨max (max No Nm) Nf, ?_⟩
  intro ξ hξ T hT hN w hw y hy v Ccut Pfree
  obtain ⟨hy0,hy1,hy2⟩ := hy
  have hyall : ∀ i, ‖y i‖ = 1 := by
    intro i
    fin_cases i
    · change ‖y 0‖ = 1
      rw [hy0,norm_one]
    · exact hy1
    · exact hy2
  have hNo : No ≤ T.scale := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNm : Nm ≤ T.scale := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNf : Nf ≤ T.scale := (le_max_right _ _).trans hN
  have hTshape := D.bounded_shape T hT
  have hpw : p ≤ Pfree := hpressure w hw
  have hpw₀ : 0 < Pfree := hp.trans_le hpw
  obtain ⟨C,hC⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  obtain ⟨W,B,hrep⟩ := hgram w hw T y hy0 hy1 hy2
  let coeffF (P : RGTorusPattern T) :=
    rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C v y P
  have hof (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :=
    ho w hw T hTshape hNo P (C.torus_fat_shape T hT P hP)
  let ordChart (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hof P hP)
    else TorusFirstTreesInputChart.ordinary P
  have hweights : Ccut.cutoff.weights = v := hcutWeights w hw
  have hordFat (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ordChart P = Classical.choose (hof P hP) := dite_eq_left hP
  have hordThin (P : RGTorusPattern T) (hP : ¬ C.torusFatPart T hT P ≠ 0) :
      ordChart P = TorusFirstTreesInputChart.ordinary P := dite_eq_right hP
  have hdet (P : RGTorusPattern T) : ((ordChart P).patchMatrix Ccut.cutoff.weights y).det ≠ 0 := by
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · rw [hordFat P hP, hweights]
      exact ((Classical.choose_spec (hof P hP)) y hy0 hy1 hy2).1
    · rw [hordThin P hP, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  refine ⟨C,Cg,u,W,B,hrep,ordChart,hdet,?_⟩
  intro q hq hqr
  have hqChart := hqr.trans (min_le_left rChart rRow)
  have hOrd := hord w hw T y hy0 hy1 hy2 W B hrep q hq hqChart
  refine ⟨hOrd,?_,?_⟩
  · intro P hP
    obtain ⟨ch,hch⟩ := hm w hw T hTshape hNm P hP
    obtain ⟨hdet,hbound⟩ := hch y hy0 hy1 hy2
    exact ⟨ch, by simpa only [hweights] using hdet, hbound W B hrep q hq hqChart⟩
  let δt := ENNReal.ofReal (Kt*Real.exp (-D.c₀*Real.rpow β (2/5)))
  let δf := ENNReal.ofReal (Kf*Real.exp (-(3*p/32)*D.fatSize β))
  have hδ : δt + δf ≤ ENNReal.ofReal ((Kt+Kf)*Real.exp (-b₀*Real.rpow β (2/5))) := by
    have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
    have hrp : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    have hB : D.c₀ * Real.rpow β (2/5) ≤ D.fatSize β :=
      (mul_le_mul_of_nonneg_left hpow D.c₀_pos.le).trans (D.fatSize_lower β hβ)
    dsimp [δt,δf]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hrp)) hKt.le
    · apply mul_le_mul_of_nonneg_left _ hKf.le
      apply Real.exp_le_exp.mpr
      rw [neg_mul,neg_mul,neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hrp).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB (by positivity))
  refine ⟨δt,δf,hδ,?_⟩
  intro root
  let wt (P : RGTorusPattern T) (v : ℝ) :=
    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
  let thin (P : RGTorusPattern T) :=
    ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity Ccut y q (c*Real.exp q)
      (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C v y P) W B)
  let fat (P : RGTorusPattern T) :=
    ENNReal.ofReal ((ordChart P).activity Ccut y q (c*Real.exp q) (coeffF P) W B)
  constructor
  · have hthin := htBudget hβ ξ hξ C T hT thin (fun P => ?_) root
    swap
    · apply ENNReal.ofReal_le_ofReal
      apply (hOrd P _).trans
      have hcP := (hC T hT v y hyall P).1
      rw [rgTorusPatternSupport_card] at hcP
      change ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C v y P‖ *
        L^(2 * rgTorusPatternSize P) ≤ (L * rgFermionThinRate D β)^(2 * rgTorusPatternSize P)
      rw [mul_pow]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right hcP (pow_nonneg (zero_le_one.trans hL) (2*rgTorusPatternSize P))
    refine le_trans ?_ hthin
    apply ENNReal.tsum_le_tsum
    intro P
    split_ifs
    · rw [hweights]
      apply mul_le_mul_of_nonneg_left _ bot_le
      change wt P (Pfree/16) ≤ wt P vmax
      unfold wt
      rw [firstTreeExpWeight_ofReal _ (by positivity), firstTreeExpWeight_ofReal _ hvmax]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (freeDimerPressure_le_log_two v) (by norm_num))
        (Nat.cast_nonneg _)))
    · exact le_rfl
  · have hz (P : RGTorusPattern T) (hP : C.torusFatPart T hT P = 0) : fat P = 0 := by
      simp [fat,coeffF,rgTorusLabelledFatCoefficient,hP,TorusFirstTreesInputChart.activity,
        torusFirstTrees_fatChartEnvelope]
    have hf (P : RGTorusPattern T) :
        fat P ≤ ENNReal.ofReal (Real.exp (-(Pfree/2)*rgTorusPatternSize P)) := by
      by_cases hP : C.torusFatPart T hT P ≠ 0
      · apply ENNReal.ofReal_le_ofReal
        have hcf := (hC T hT v y hyall P).2
        rw [rgTorusPatternSupport_card] at hcf
        push_cast at hcf
        have hcf' : ‖coeffF P‖ ≤ Real.exp ((Pfree/32)*(2*(rgTorusPatternSize P : ℝ))) :=
          hcf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (hεCoef.trans (div_le_div_of_nonneg_right hpw (by norm_num))) (by positivity)))
        change (ordChart P).activity Ccut y q (c*Real.exp q) (coeffF P) W B ≤ _
        rw [hordFat P hP]
        exact ((Classical.choose_spec (hof P hP)) y hy0 hy1 hy2).2 W B hrep q hq hqChart
            (coeffF P) hcf'
      · rw [hz P (not_not.mp hP)]
        exact bot_le
    let vfat (P : RGTorusPattern T) := fat P * wt P (Pfree/16)
    have hV (P : RGTorusPattern T) :
        vfat P ≤ ENNReal.ofReal (Real.exp (-(3*p/8)*rgTorusPatternSize P)) := by
      unfold vfat wt
      rw [firstTreeExpWeight_ofReal _ (by positivity), rgTorusPatternSupport_card]
      apply (mul_le_mul_of_nonneg_right (hf P) bot_le).trans
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [mul_le_mul_of_nonneg_right hpw (Nat.cast_nonneg (α := ℝ) (rgTorusPatternSize P))]
    have hbound := hfBudget ξ hξ C T hT hNf vfat (fun P hP => by simp [vfat,hz P hP]) hV root
    dsimp [δf]
    rw [show -(3*p/8 - 2*0)/4 = -(3*p/32) by ring] at hbound
    have hzero (P : RGTorusPattern T) :
        TiltedIsing.Impl.rootedTreeExpWeight 0 (rgTorusPatternSupport P) = 1 := by
      simpa only [ENNReal.ofReal_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one] using
        firstTreeExpWeight_ofReal 0 le_rfl (rgTorusPatternSupport P)
    have hsize : (family.slice β).fatSize β = D.fatSize β := rfl
    simpa only [vfat,wt,ENNReal.ofReal_zero,hzero,mul_one,hsize,fat,coeffF,hweights] using hbound

set_option backward.isDefEq.respectTransparency false in
/-- Common zero-source and marked chart budgets from the planar uniform
exterior estimates and the compact pressure floor. Both bounds use the
same quantitative first-step cutoff and are uniform in unit twists. -/
theorem witnessFirstStep_chartBudgets_of_uniformExternal
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c p dcap M b : ℝ) (hc : 0 < c) (hp : 0 < p) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    ∃ r G L K₀ b₀ : ℝ,
      0 < r ∧ 0 < G ∧ 1 ≤ L ∧ 0 < K₀ ∧ 0 < b₀ ∧
      let cutOf : RgCutoffFamily Ξ := fun _ _ _ w _ => witnessFirstStepPressureCutoff c dcap M hc hdcap hM w
      (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
        w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
            (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y)
            x z) ≤ ENNReal.ofReal G) ∧
      WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀ := by
  obtain ⟨d₀, hd₀, hcut, hmargin⟩ :=
    witnessFirstStepPressureCutoff_radiusBounds K hK c p dcap M hc hp hdcap hM hpressure
  exact witnessFirstStep_chartBudgets_of_radiusBounds D marked K hK hparity hexistence
    (witnessFirstStepPressureCutoff c dcap M hc hdcap hM) c p M b d₀
    hc hp hM hb hd₀ hcut (fun _ _ => rfl) (fun _ _ => rfl) hmargin hpressure hplanar

/-- The compact-weight witness estimate at the quantitative first-step
cutoff. The common pressure floor and planar exterior bounds have the
forms supplied by `freeDimerPressure_uniform_lowerBound` and
`firstIntegrationExternalKernel_bounds_uniform`. The estimate includes
every unit twist, the scalar coefficient, and noncontractible supports
(the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstIntegrationCanonicalWithUnit_of_uniformExternal
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c p dcap M b : ℝ) (hc : 0 < c) (hp : 0 < p) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    WitnessFirstIntegrationCanonicalWithUnit D marked K
      (fun _ _ _ w _ => witnessFirstStepPressureCutoff c dcap M hc hdcap hM w) c := by
  obtain ⟨r,G,L,K₀,b₀,hr,hG,hL,hK₀,hb₀,hrow,hcharts⟩ :=
    witnessFirstStep_chartBudgets_of_uniformExternal D marked K hK hparity hexistence
      c p dcap M b hc hp hdcap hM hb hpressure hplanar
  exact witnessFirstIntegrationCanonicalWithUnit_of_commonCutoffBudgets D marked K _ c hc
    p r G L K₀ b₀ hp hr hG hL hK₀ hb₀ hpressure hrow hcharts

/-- Projection of the uniform pressure-cutoff estimate to the canonical norm. -/
theorem witnessFirstIntegrationCanonical_of_uniformExternal
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c p dcap M b : ℝ) (hc : 0 < c) (hp : 0 < p) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    WitnessFirstIntegrationCanonicalStatement D marked K
        (fun _ _ _ w _ => witnessFirstStepPressureCutoff c dcap M hc hdcap hM w) := by
  exact (witnessFirstIntegrationCanonicalWithUnit_of_uniformExternal D marked K hK hparity hexistence
    c p dcap M b hc hp hdcap hM hb hpressure hplanar).canonical hc

/-- Statement for the fixed-weight specialization of the bound in the proof of Proposition 5.46 [`prop:witness-first-integration`], at the quantitative pressure cutoff.
The compact set is the singleton of the prescribed weight `w`. The exterior
constant `M` is supplied by the planar estimate at this weight and
fixes the cutoff throughout the conclusion. The canonical statement supplies
one set of norm and decay constants for all unit twists, positions and
witness sizes, including the scalar and noncontractible terms. -/
theorem witnessFirstIntegrationCanonicalWithUnit_pressureCutoff_fixedWeight
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : NormalizedLiquidWeight) (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    ∃ M : ℝ, ∃ hM : 0 < M, WitnessFirstIntegrationCanonicalWithUnit D marked {w}
      (fun _ _ _ v _ => witnessFirstStepPressureCutoff c dcap M hc hdcap hM v) c := by
  obtain ⟨M,b,hM,hb,hplanar⟩ := firstIntegrationExternalKernel_bounds
    w.toLiquidHoneycombWeights firstParametersProfile.gevrey firstParametersProfile.support
  let p := freeDimerPressure w.toLiquidHoneycombWeights
  have hp : 0 < p := (fatPatternPositivePressure w.toLiquidHoneycombWeights).2
  refine ⟨M,hM,witnessFirstIntegrationCanonicalWithUnit_of_uniformExternal D marked {w} isCompact_singleton
    hparity hexistence c p dcap M b hc hp hdcap hM hb ?_ ?_⟩
  · intro v hv
    have hvw : v = w := Set.mem_singleton_iff.mp hv
    subst v
    exact le_rfl
  · intro v hv d hd hd₁ j a ha
    have hvw : v = w := Set.mem_singleton_iff.mp hv
    subst v
    exact (hplanar d hd hd₁ j a ha).2

/-- The canonical norm at fixed weight, with the same cutoff as the
local estimate that also carries the partition unit. -/
theorem witnessFirstIntegrationCanonical_pressureCutoff_fixedWeight
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : NormalizedLiquidWeight) (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    ∃ M : ℝ, ∃ hM : 0 < M, WitnessFirstIntegrationCanonicalStatement D marked {w}
      (fun _ _ _ v _ => witnessFirstStepPressureCutoff c dcap M hc hdcap hM v) := by
  obtain ⟨M,hM,h⟩ := witnessFirstIntegrationCanonicalWithUnit_pressureCutoff_fixedWeight
    D marked hparity hexistence w c dcap hc hdcap
  exact ⟨M,hM,h.canonical hc⟩

end TiltedIsing.Impl.Transfer
