-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticRestart
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.GMT20UVKineticPlanarSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # The scale-zero kinetic ratio on the C.3 reference history -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem wardKinetic_weight_bound (μ : VectorMeasure (ℝ × ℝ) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal C) :
    let w (x : ℝ × ℝ) := 1 + ‖x‖^2
    Integrable w μ.variation ∧ (∫ x, w x ∂μ.variation) ≤ C := by
  intro w
  have hw : Continuous w := continuous_const.add (continuous_norm.pow 2)
  have hw₀ (x : ℝ × ℝ) : 0 ≤ w x := by dsimp only [w]; positivity
  have hEq (x : ℝ × ℝ) : ENNReal.ofReal (w x) = 1 + ENNReal.ofReal (‖x‖^2) := by
    rw [show w x = 1 + ‖x‖^2 from rfl, ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
  have hF : (∫⁻ x, ENNReal.ofReal (w x) ∂μ.variation) ≤ ENNReal.ofReal C := by
    simpa only [hEq] using h
  refine ⟨⟨hw.aestronglyMeasurable,?_⟩,?_⟩
  · change (∫⁻ x, ‖w x‖ₑ ∂μ.variation) < ⊤
    simp only [← ofReal_norm, Real.norm_of_nonneg (hw₀ _)]
    exact hF.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw₀) hw.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF).trans_eq (ENNReal.toReal_ofReal hC)

private theorem wardKinetic_second_moment (μ : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal C) :
    Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation ∧ (∫ x, ‖x‖^2 ∂μ.variation) ≤ C := by
  obtain ⟨hi,hb⟩ := wardKinetic_weight_bound μ hC h
  have h₀ : Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation := by
    refine hi.mono' (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left zero_le_one
  exact ⟨h₀,(integral_mono h₀ hi fun x => le_add_of_nonneg_left zero_le_one).trans hb⟩

private theorem wardKinetic_mesh_tendsto {ι : Type*} {l : Filter ι}
    (T : ι → ℝ) (μ : ι → VectorMeasure (ℝ × ℝ) ℂ) (ν : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure ν.variation] (C : ℝ) (hC : 0 ≤ C) (hT : Tendsto T l atTop)
    (hν : (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂ν.variation) ≤ ENNReal.ofReal C)
    (hμ : ∀ᶠ i in l, IsFiniteMeasure (μ i).variation ∧
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ i).variation) ≤ ENNReal.ofReal C)
    (hVar : Tendsto (fun i => VectorMeasure.etvDist (μ i) ν) l (𝓝 0)) :
    Tendsto (fun i => twoPointFourierMeshTwo (T i) (μ i)) l (𝓝 (twoPointFourierFirstMomentTwo ν)) := by
  obtain ⟨hνI,hνB⟩ := wardKinetic_second_moment ν hC hν
  have hMom : Tendsto (fun i => twoPointFourierFirstMomentTwo (μ i)) l
      (𝓝 (twoPointFourierFirstMomentTwo ν)) :=
    twoPointFourierFirstMomentTwo_tendsto_of_etvDist μ ν hνI (add_nonneg hC hC)
      (hμ.mono fun i hi => by
        have := hi.1
        obtain ⟨hI,hB⟩ := wardKinetic_second_moment (μ i) hC hi.2
        exact ⟨hi.1,hI,add_le_add hB hνB⟩) hVar
  have hBound : Tendsto (fun i => (6 * Real.pi / T i) * C) l (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp hT
    simpa only [Function.comp_def, mul_zero, zero_mul, div_eq_mul_inv] using
      (hInv.const_mul (6 * Real.pi)).mul_const C
  have hError : Tendsto (fun i => twoPointFourierMeshTwo (T i) (μ i) -
      twoPointFourierFirstMomentTwo (μ i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
    filter_upwards [hμ, hT.eventually_gt_atTop (0 : ℝ)] with i hi hti
    have := hi.1
    obtain ⟨hI,hB⟩ := wardKinetic_second_moment (μ i) hC hi.2
    exact (norm_twoPointFourierMeshTwo_sub_firstMoment_le (μ i) hI hti).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  simpa only [sub_add_cancel, zero_add] using hError.add hMom

private theorem wardKinetic_mode_eventually (c : ℝ) (hc : 0 < c) (n : ℤ × ℤ) :
    ∀ᶠ L : ℝ in atTop, n ∈ irModes c L := by
  have hn : Tendsto (fun L : ℝ => planeNorm (adaptedMode L n)) atTop (𝓝 0) := by
    have he (L : ℝ) : adaptedMode L n = L⁻¹ • adaptedMode 1 n := by
      ext <;> simp only [adaptedMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv] <;> ring
    have hFn : (fun L : ℝ => planeNorm (adaptedMode L n)) =
        (fun L : ℝ => ‖L⁻¹‖ * planeNorm (adaptedMode 1 n)) := by
      funext L
      rw [he L, planeNorm_smul, Real.norm_eq_abs]
    rw [hFn]
    simpa only [norm_zero, zero_mul] using
      ((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).norm.mul_const
        (planeNorm (adaptedMode 1 n)))
  filter_upwards [hn.eventually (gt_mem_nhds hc), eventually_gt_atTop (0 : ℝ)] with L hL hL₀
  by_contra h
  exact hL.not_ge (le_planeNorm_of_not_mem_irModes hc hL₀ h)

private theorem wardKinetic_firstMoment_bound (μ : VectorMeasure (ℝ × ℝ) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal C) :
    ‖twoPointFourierFirstMomentTwo μ‖ ≤ C := by
  obtain ⟨hi,hb⟩ := wardKinetic_weight_bound μ hC h
  let B := ContinuousLinearMap.mul ℝ ℂ
  let f (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  have hf (x : ℝ × ℝ) : ‖f x‖ ≤ 1 + ‖x‖^2 := by
    simp only [f, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)])
  have hiF : Integrable (fun x => ‖f x‖) μ.variation := by
    have hc : Continuous f := by unfold f; fun_prop
    exact hi.mono' hc.norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_norm] using hf x)
  exact (VectorMeasure.norm_integral_le_integral_norm (μ := μ) (B := B) (f := f)).trans
    ((mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hB).trans
      ((integral_mono hiF hi hf).trans hb))

/-- Compact Gaussian widths and a positive discriminant floor give one disc
for the actual kinetic jet and a uniform linear bound for the absorbed ratio. -/
theorem packet7C3WardUVRestart_kinetic_tendsto_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d : ℝ) (hd : 0 < d) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧
      ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let P := packet7C3Parameters G
        let c := packet7InitialRadius G
        let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
        d ≤ P.discriminant →
        ∃ J : ℂ → ℂ, J 0 = 0 ∧ AnalyticOnNhd ℂ J (ball 0 R) ∧
          ∀ g ∈ ball (0 : ℂ) R,
            Tendsto (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) atTop (𝓝 (J g)) ∧
            ‖P.scalarRatio (limitLocalValues c (V g))‖ ≤ B * ‖g‖ ∧
            ‖P.scalarRatio (limitLocalValues c (V g))‖ ≤ 1/2 := by
  obtain ⟨γ,hγ,C,hC,H⟩ := nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop K hK hpos
  obtain ⟨ε,hε,HRestart⟩ := packet7C3WardUVRestart_gradTwo_hasSum_of_pinnedLimits_on_compact K hK hpos
  let A : ℝ := Fintype.card (Fin 2 → Bool × Bool) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let B := 2*A/(d*γ)
  have hBnonneg : 0 ≤ B := by dsimp only [B]; positivity
  let R₀ := min (min (γ/2) ε * d) (1 / (2*(B+1)))
  have hR₀ : 0 < R₀ := lt_min (mul_pos (lt_min (half_pos hγ) hε) hd)
    (by positivity)
  refine ⟨R₀,B,hR₀,hBnonneg,?_⟩
  intro G hWidth P c V hFloor
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let s := c/2
  dsimp only at H
  choose U W hCut hVol hB using H
  let w : K := ⟨s,hWidth⟩
  let Side := {T : ℝ // 1 ≤ T}
  let T (L : ℝ) : Side := ⟨max 1 (s*L), le_max_left _ _⟩
  have hT : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a.val/s)] with L hL
    exact (by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL : a.val ≤ s*L)
      |>.trans (le_max_right _ _)
  have hTl : Tendsto (fun a : Side => a.val) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (⟨max 1 t, le_max_left _ _⟩ : Side)] with a ha
    exact (le_max_right _ _).trans ha
  have hTeq : ∀ᶠ L : ℝ in atTop, (T L).val = s*L ∧ 1 ≤ s*L := by
    filter_upwards [eventually_ge_atTop (1/s)] with L hL
    have hside : 1 ≤ s*L := by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL
    exact ⟨max_eq_right hside,hside⟩
  let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  classical
  let U' β (t : Side) r := ((U β w t (r+1)).map D)
  let W' β r := ((W β w (r+1)).map D)
  let b (r : ℕ) := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierFirstMomentTwo (W' β r) else 0
  let bT (t : Side) r := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierMeshTwo t.val (U' β t r) else 0
  have hU' (β : Fin 2 → Bool × Bool) (t : Side) (r : ℕ) :
      IsFiniteMeasure (U' β t r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(U' β t r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).1 t
    have := h.1
    exact ⟨inferInstanceAs (IsFiniteMeasure ((U β w t (r+1)).map D).variation),h.2⟩
  have hW' (β : Fin 2 → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (W' β r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(W' β r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).2
    have := h.1
    exact ⟨inferInstanceAs (IsFiniteMeasure ((W β w (r+1)).map D).variation),h.2⟩
  have hLimitOrder (r : ℕ) : Tendsto (fun t : Side => bT t r) atTop (𝓝 (b r)) := by
    apply tendsto_finsetSum
    intro β _
    by_cases h : keep β
    · simp only [ite_eq_left h]
      have := (hW' β r).1
      refine wardKinetic_mesh_tendsto Subtype.val (fun t : Side => U' β t r) (W' β r)
        (C/γ^(r+1)) (by positivity) hTl (hW' β r).2
        (Eventually.of_forall fun t => hU' β t r) ?_
      have hVolr := hVol β w (r+1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hVolr
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun t => ?_)
      rw [VectorMeasure.etvDist_comm]
      exact displacement_etvDist_le D hD _ _
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  have hb (r : ℕ) : ‖b r‖ ≤ A/γ^(r+1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _β : Fin 2 → Bool × Bool, C/γ^(r+1) := Finset.sum_le_sum fun β _ => by
        split_ifs
        · exact wardKinetic_firstMoment_bound (W' β r) (by positivity) (hW' β r).2
        · simp only [norm_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, mul_div_assoc]
  have hbT (t : Side) (r : ℕ) : ‖bT t r‖ ≤ A/γ^(r+1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _β : Fin 2 → Bool × Bool, C/γ^(r+1) := Finset.sum_le_sum fun β _ => by
        split_ifs
        · have := (hU' β t r).1
          obtain ⟨hi,hBound⟩ := wardKinetic_weight_bound (U' β t r) (by positivity) (hU' β t r).2
          exact (norm_mesh_le (U' β t r) hi (zero_lt_one.trans_le t.property)).trans hBound
        · simp only [norm_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, mul_div_assoc]
  let Δ : ℂ := P.discriminant
  let J (g : ℂ) := ∑' r, ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * b r
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  let majorant (r : ℕ) := P.sqrtDisc * A * (1/2 : ℝ)^(r+1)
  have hMajorant : Summable majorant := by
    exact (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).mul_left _)
  have hMin (g : ℂ) (hg : g ∈ ball 0 R₀) : ‖g / Δ‖ < min (γ/2) ε := by
    rw [norm_div, div_lt_iff₀ hΔ]
    have hdΔ : d ≤ ‖Δ‖ := hFloor.trans_eq (Complex.norm_of_nonneg P.discriminant_pos.le).symm
    exact ((mem_ball_zero_iff.mp hg).trans_le (min_le_left _ _)).trans_le
      (mul_le_mul_of_nonneg_left hdΔ (lt_min (half_pos hγ) hε).le)
  have hDom (g : ℂ) (hg : g ∈ ball 0 R₀) (r : ℕ) (x : ℂ) (hx : ‖x‖ ≤ A/γ^(r+1)) :
      ‖((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * x‖ ≤ majorant r := by
    have hs' : ‖g / Δ‖ / γ ≤ 1/2 :=
      (div_le_iff₀ hγ).mpr ((hMin g hg).le.trans
        ((min_le_left _ _).trans_eq (by ring : γ/2 = (1/2)*γ)))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
    calc
      _ ≤ (‖g / Δ‖^(r+1) * P.sqrtDisc) * (A/γ^(r+1)) :=
        mul_le_mul_of_nonneg_left hx (by positivity [P.sqrtDisc_pos])
      _ = P.sqrtDisc * A * (‖g / Δ‖/γ)^(r+1) := by rw [div_pow]; ring
      _ ≤ majorant r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs' _) (mul_nonneg P.sqrtDisc_pos.le hA)
  let F (r : ℕ) (g : ℂ) := ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * b r
  have hF (r : ℕ) : AnalyticOnNhd ℂ (F r) (ball 0 R₀) := fun _ _ =>
    (((analyticAt_id.div_const (c := Δ)).pow (r+1)).mul analyticAt_const).mul analyticAt_const
  have hJ : AnalyticOnNhd ℂ J (ball 0 R₀) := by
    have hC := (tendstoUniformlyOn_tsum_nat (f := F) hMajorant
      (fun r g hg => hDom g hg r _ (hb r))).tendstoLocallyUniformlyOn
    have hD : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun g => ∑ r ∈ Finset.range n, F r g) (ball 0 R₀) :=
      Eventually.of_forall fun n => ((Finset.range n).analyticOnNhd_fun_sum fun r _ => hF r).differentiableOn
    exact (hC.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball
  have hJ0 : J 0 = 0 := by simp [J]
  have hJV (g : ℂ) (hg : g ∈ ball 0 R₀) :
      Tendsto (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) atTop (𝓝 (J g)) := by
    have hSeries := tendsto_tsum_of_dominated_convergence hMajorant (fun r =>
      ((hLimitOrder r).comp hT).const_mul ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)))
      (Eventually.of_forall fun L r => hDom g hg r _ (hbT (T L) r))
    refine hSeries.congr' ?_
    let N : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
    have hMode : ∀ᶠ L : ℝ in atTop, ∀ n ∈ N, n ∈ irModes c L :=
      (N.eventually_all).mpr fun n _ => wardKinetic_mode_eventually c (by linarith) n
    filter_upwards [hTeq,hMode,eventually_gt_atTop (0 : ℝ)] with L hTL hML hL
    let periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    let t : Side := ⟨s*L, hTL.2⟩
    have ht : T L = t := Subtype.ext hTL.1
    have h := HRestart G hWidth L hL hs hTL.2 k hk top (hTop L hL) hML
      (fun β r => U β w t (r+1)) (fun β r => ((hB β w (r+1) (by omega)).1 t).1)
      (fun β r => hCut β w t top (r+1)) g ((hMin g hg).trans_le (min_le_right _ _))
    simp only [Function.comp_apply, ht]
    exact h.tsum_eq
  refine ⟨J,hJ0,hJ,?_⟩
  intro g hg
  refine ⟨hJV g hg,?_⟩
  have hz : ‖g/Δ‖/γ ≤ 1/2 := (div_le_iff₀ hγ).mpr
    ((hMin g hg).le.trans ((min_le_left _ _).trans_eq (by ring : γ/2 = (1/2)*γ)))
  have hdΔ : d ≤ ‖Δ‖ := hFloor.trans_eq (Complex.norm_of_nonneg P.discriminant_pos.le).symm
  have hRatio : ‖P.scalarRatio (limitLocalValues c (V g))‖ ≤ B * ‖g‖ := by
    change ‖-(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2)) /
      (P.sqrtDisc : ℂ)‖ ≤ _
    rw [(hJV g hg).limUnder_eq, norm_div, norm_neg, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
    have hTerm (r : ℕ) : ‖F r g‖ ≤ (P.sqrtDisc * A * (‖g/Δ‖/γ)) * (1/2 : ℝ)^r := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
      calc
        _ ≤ (‖g/Δ‖^(r+1)*P.sqrtDisc) * (A/γ^(r+1)) :=
          mul_le_mul_of_nonneg_left (hb r) (by positivity [P.sqrtDisc_pos])
        _ = (P.sqrtDisc * A * (‖g/Δ‖/γ)) * (‖g/Δ‖/γ)^r := by
          rw [pow_succ, pow_succ, div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hz _) (by positivity [P.sqrtDisc_pos])
    have hSummable := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left (P.sqrtDisc * A * (‖g/Δ‖/γ))
    have hNorm := hSummable.of_nonneg_of_le (fun r => norm_nonneg (F r g)) hTerm
    have hTotal : ‖J g‖ ≤ (P.sqrtDisc * A * (‖g/Δ‖/γ)) * 2 := by
      refine (norm_tsum_le_tsum_norm hNorm).trans ((hNorm.tsum_le_tsum hTerm hSummable).trans_eq ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    apply (div_le_iff₀ P.sqrtDisc_pos).mpr
    refine hTotal.trans ?_
    have hCoupling : ‖g/Δ‖ ≤ ‖g‖/d := by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd hdΔ
    calc
      _ ≤ (P.sqrtDisc * A * ((‖g‖/d)/γ))*2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hCoupling hγ.le)
          (mul_nonneg P.sqrtDisc_pos.le hA)) (by norm_num)
      _ = B * ‖g‖ * P.sqrtDisc := by dsimp only [B]; ring
  refine ⟨hRatio,hRatio.trans ?_⟩
  have hgR := ((mem_ball_zero_iff.mp hg).trans_le (min_le_right _ _)).le
  calc
    _ ≤ (B+1) * (1/(2*(B+1))) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hgR (norm_nonneg _) (by positivity)
    _ = 1/2 := by field_simp [show B+1 ≠ 0 by positivity]

/-- The actual diagonal kinetic jet of the scale-zero C.3 restart has
a signed plane limit on a common coupling disc, before choosing the
period. The limiting normalization ratio is holomorphic and smaller
than one on a possibly smaller disc. -/
theorem packet7C3WardUVRestart_kinetic_tendsto_on_disc
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
    ∃ R > 0, ∃ J : ℂ → ℂ,
      J 0 = 0 ∧ AnalyticOnNhd ℂ J (ball 0 R) ∧
      ∀ g ∈ ball (0 : ℂ) R,
        Tendsto (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) atTop (𝓝 (J g)) ∧
        ‖P.scalarRatio (limitLocalValues c (V g))‖ < 1 := by
  intro P c V
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R,B,hR,hB,H⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_compact
    {c/2} isCompact_singleton (singleton_subset_iff.mpr hs) P.discriminant P.discriminant_pos
  obtain ⟨J,hJ₀,hJ,hJet⟩ := H G rfl le_rfl
  exact ⟨R,hR,J,hJ₀,hJ,fun g hg => ⟨(hJet g hg).1,(hJet g hg).2.2.trans_lt
    (by norm_num)⟩⟩

/-- The first absorbed shell has nonzero field and covariance
divisors throughout a coupling disc of the actual C.3 restart. -/
theorem packet7C3WardUVRestart_kineticDivisors_ne_zero_on_disc
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let z (g : ℂ) := P.scalarRatio (limitLocalValues c
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
    ∃ R > 0, ∀ g ∈ ball (0 : ℂ) R,
      1 + z g ≠ 0 ∧ ∀ q : ℝ × ℝ, 1 + z g * (P.irCutoff c 0 q : ℂ) ≠ 0 := by
  intro P c z
  obtain ⟨R,hR,_,_,_,hGuard⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_disc G
  refine ⟨R,hR,fun g hg => ?_⟩
  have hSmall : ‖z g‖ < 1 := (hGuard g hg).2
  have hne (u : ℂ) (hu : ‖u‖ ≤ 1) : 1 + z g * u ≠ 0 := by
    have hProd : ‖z g * u‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt hSmall
    intro he
    have hEq : z g * u = -1 := eq_neg_of_add_eq_zero_right he
    simp only [hEq, norm_neg, norm_one, lt_self_iff_false] at hProd
  refine ⟨by simpa only [mul_one] using hne 1 (norm_one.le), fun q => hne _ ?_⟩
  unfold irCutoff irProfile
  rw [Complex.norm_of_nonneg (P.chi.nonneg _)]
  exact P.chi.le_one _

end TiltedIsing.Impl.Reference
