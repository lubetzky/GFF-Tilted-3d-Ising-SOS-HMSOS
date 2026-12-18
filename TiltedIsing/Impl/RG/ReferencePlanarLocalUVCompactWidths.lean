-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLocalEndpoint
import TiltedIsing.Impl.RG.ReferencePlanarWidthCompactComparison
import Mathlib.Tactic

/-! # Ultraviolet removal in the matching-scale local comparison -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem localMoment_error_of_weight
    {X : Type*} [MeasurableSpace X] (μ ν : VectorMeasure X ℂ)
    (F : X → ℝ) (hF : Measurable F) (W : X → ℝ≥0∞)
    (hW : ∀ᵐ x ∂(μ.variation + ν.variation), ‖F x‖ₑ ≤ W x)
    (hμ : (∫⁻ x, W x ∂μ.variation) ≠ ⊤) (hν : (∫⁻ x, W x ∂ν.variation) ≠ ⊤)
    (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hΔ : (∫⁻ x, W x ∂(μ-ν).variation) ≤ b) :
    ‖referenceTorus_localMoment μ F - referenceTorus_localMoment ν F‖ ≤ b.toReal := by
  have hi (m : VectorMeasure X ℂ)
      (hm : m.variation ≤ μ.variation + ν.variation)
      (hf : (∫⁻ x, W x ∂m.variation) ≠ ⊤) : m.Integrable F :=
    ⟨hF.aestronglyMeasurable,
      (lintegral_mono_ae (ae_mono hm hW)).trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  have hI := VectorMeasure.integral_sub_vectorMeasure
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (hi μ (Measure.le_add_right le_rfl) hμ) (hi ν (Measure.le_add_left le_rfl) hν)
  unfold referenceTorus_localMoment
  rw [← hI]
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hb, ofReal_norm]
  refine (VectorMeasure.enorm_integral_le_lintegral_enorm_transpose).trans ?_
  rw [VectorMeasure.variation_transpose_lsmul]
  exact (lintegral_mono_ae (ae_mono VectorMeasure.variation_sub_le hW)).trans hΔ

private theorem cutoffTendsto_of_localErrors
    (u : ℕ → ℕ → ℂ) (v t : ℕ → ℂ) (p : ℂ) (A B : ℕ → ℝ)
    (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hu : ∀ N, Tendsto (fun k => u k N) atTop (𝓝 (v N)))
    (ht : ∀ N, ∀ᶠ k in atTop, ‖t k - u k N‖ ≤ A N)
    (hp : ∀ N, ‖v N - p‖ ≤ B N) :
    Tendsto t atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨N, hAn, hBn⟩ := ((hA.eventually (Iio_mem_nhds he)).and
    (hB.eventually (Iio_mem_nhds he))).exists
  filter_upwards [ht N, Metric.tendsto_nhds.mp (hu N) _ he] with k hk hv
  rw [dist_eq_norm] at hv ⊢
  calc
    ‖t k - p‖ ≤ ‖t k - u k N‖ + ‖u k N - v N‖ + ‖v N - p‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact (dist_triangle _ (v N) _).trans (add_le_add_left (dist_triangle _ (u k N) _) _)
    _ < ε := by linarith [hp N]

/-- Fixed-order local moments and their all-order geometric ultraviolet
bounds at the indicated width, radius and constant. -/
@[expose] def ReferencePlanarMatchingLocalUVBoundsAtWidth
    {f : ℕ} (w : ℝ) (hw : 0 < w) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ)
    (γ C : ℝ) : Prop :=
    ∀ r : ℕ, ∀ hr : 0 < r,
    letI : Nonempty (Fin (r+0)) := ⟨⟨0, by simpa using hr⟩⟩
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    let P (N : ℕ) := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α 0 N j
    let T (k N : ℕ) :=
      referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
        (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
        (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
          (div_pos (referencePlanar_side_pos k) hw) hw) Fin.elim0 α N 0 N j
    ∃ (μP : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (μT : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      Tendsto (fun N => (μP - P N).variation univ) atTop (𝓝 0) ∧
      (∀ k, w ≤ referencePlanar_side k →
        Tendsto (fun N => (μT k - T k N).variation univ) atTop (𝓝 0)) ∧
      Tendsto (fun k => referenceTorus_localMoment (μT k) F) atTop
        (𝓝 (referenceTorus_localMoment μP F)) ∧
      ‖referenceTorus_localMoment μP F‖ ≤ C / γ^r ∧
      (∀ k, w ≤ referencePlanar_side k → ‖referenceTorus_localMoment (μT k) F‖ ≤ C / γ^r) ∧
      (∀ N, ‖referenceTorus_localMoment (P N) F - referenceTorus_localMoment μP F‖ ≤
        (C / γ^r) * (3/4 : ℝ)^N) ∧
      (∀ k, w ≤ referencePlanar_side k → ∀ N,
        ‖referenceTorus_localMoment (T k N) F - referenceTorus_localMoment (μT k) F‖ ≤
          (C / γ^r) * (3/4 : ℝ)^N) ∧
      IsFiniteMeasure μP.variation ∧
      ∀ k, w ≤ referencePlanar_side k → IsFiniteMeasure (μT k).variation

/-- Ultraviolet removal preserves convergence of the local readouts at the
matching scale along the square tori. A common radius controls the
readouts and their geometric cutoff errors simultaneously across a positive
width interval and at every positive coupling order. The limits are on the same pinned chart as the finite bands. -/
theorem referencePlanar_p115_matchingLocalUVLimit_Icc
    {f : ℕ}
    (lo hi : ℝ) (hlo : 0 < lo) (hih : lo ≤ hi) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ)
    (hFm : Measurable F) (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x)) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ (w : ℝ) (hw : 0 < w), lo ≤ w → w ≤ hi → ReferencePlanarMatchingLocalUVBoundsAtWidth w hw hf α F γ C := by
  let ε : ℝ := 1 / (64 * (√(1000 : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : √(1000 : ℝ) * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
    linarith
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by dsimp [θ]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)) ENNReal.one_ne_top).mp
    norm_num [θ, ENNReal.toReal_div]
  have hgeo (C : ℝ≥0∞) (hC : C ≠ ⊤) :
      Tendsto (fun N : ℕ => C*θ^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hC)
  obtain ⟨κP, hkP, HP⟩ := referencePlanar_widthEndpoint_jointBounds_Icc lo hi hlo hih
  obtain ⟨ρP, γP, BP, hρP, hγP, hBP, HPw⟩ := HP ε hε he
  obtain ⟨κ, hk, H⟩ := referencePlanar_widthTorusComparison_Icc lo hi hlo hih
  obtain ⟨ρ, hρ, γ, hγ, K, hK, d, hd, HT⟩ := H ε hε he
  let B := ENNReal.ofReal (K+d)
  let Kp := BP + 2*BP*(1-θ)⁻¹
  let Kt := B + 2*B*(1-θ)⁻¹
  let γmin := min γP γ
  let C := max ((Kp * ((ENNReal.ofReal ε⁻¹)^f)⁻¹).toReal)
    ((4*Kt * ((ENNReal.ofReal ε⁻¹)^f)⁻¹).toReal)
  have hmin : 0 < γmin := lt_min hγP hγ
  refine ⟨γmin, C, hmin, le_max_of_le_left ENNReal.toReal_nonneg, ?_⟩
  intro w hw hlw hwh
  unfold ReferencePlanarMatchingLocalUVBoundsAtWidth
  intro r hr j P T
  obtain ⟨hPAbs, hPΔ⟩ := HPw w hw hlw hwh
  let : Nonempty (Fin (r+0)) := ⟨⟨0, by simpa using hr⟩⟩
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  have hnorm (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (W : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞) (b : ℝ≥0∞)
      (hb : b ≠ ⊤) (hμ : (∫⁻ x, W x ∂μ.variation) ≤ b)
      (hW : ∀ᵐ x ∂μ.variation, ‖F x‖ₑ ≤ W x) :
      ‖referenceTorus_localMoment μ F‖ ≤ b.toReal := by
    have hfin := ne_top_of_le_ne_top hb hμ
    simpa [referenceTorus_localMoment] using
      localMoment_error_of_weight μ 0 F hFm W (by simpa using hW)
        hfin (by simp) b hb (by simpa using hμ)
  have hconvert (A : ℝ≥0∞) (δ : ℝ) (hδ : 0 < δ) (hminδ : γmin ≤ δ)
      (hA : (A * ((ENNReal.ofReal ε⁻¹)^f)⁻¹).toReal ≤ C) :
      (A * ((ENNReal.ofReal δ)^r * (ENNReal.ofReal ε⁻¹)^f)⁻¹).toReal ≤ C / γmin^r := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv] at hA ⊢
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le, ← div_eq_mul_inv,
      mul_comm (δ^r), ← div_div, div_eq_mul_inv A.toReal]
    exact (div_le_div_of_nonneg_right hA (by positivity)).trans
      (div_le_div_of_nonneg_left (le_max_of_le_left ENNReal.toReal_nonneg)
        (by positivity) (pow_le_pow_left₀ hmin.le hminδ _))
  have hvar (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (W : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞) (hV : ∀ x, 1 ≤ V x)
      (C : ℝ≥0∞) (hC : C ≠ ⊤)
      (hΔ : ∀ N, (∫⁻ x, V x ∂(μ-W N).variation) ≤ C*θ^N) :
      Tendsto (fun N => (μ-W N).variation univ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgeo C hC)
      (fun _ => zero_le) (fun N => ?_)
    rw [← lintegral_one]
    exact (lintegral_mono hV).trans (hΔ N)
  let uP := ((ENNReal.ofReal γP)^r * (ENNReal.ofReal ε⁻¹)^f)⁻¹
  have huP : uP ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (mul_ne_zero (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hγP)))
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)))))
  let cP := 2*BP*uP*(1-θ)⁻¹
  have hcP : cP ≠ ⊤ := by
    have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
    dsimp only [cP]; finiteness
  let WP := referencePlanar_steinerWeight (I := Fin f ⊕ Fin 0) κP
  obtain ⟨μP, hμP, hΔP⟩ := referencePlanar_widthEndpointCoefficient_limit_of_jointBounds
    w hf κP ε ρP hkP.le hε hρP (ENNReal.ofReal γP) BP
    (ne_of_gt (ENNReal.ofReal_pos.mpr hγP)) ENNReal.ofReal_ne_top hBP hPAbs hPΔ r Fin.elim0 α
  have hμP' : (∫⁻ x, WP x ∂μP.variation) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ hμP
    simp only [pow_zero, mul_one]
    have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
    change (BP + 2*BP*(1-θ)⁻¹)*uP ≠ ⊤
    finiteness
  have hDP (N : ℕ) : (∫⁻ x, WP x ∂(μP-P N).variation) ≤ cP*θ^N := by
    refine (hΔP N).trans_eq ?_
    simp only [cP, θ, uP, pow_zero, mul_one]
    ac_rfl
  let u := ((ENNReal.ofReal γ)^r * (ENNReal.ofReal ε⁻¹)^f)⁻¹
  have hu : u ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (mul_ne_zero (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)))
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)))))
  let c := 2*B*u*(1-θ)⁻¹
  have hc : c ≠ ⊤ := by
    have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
    dsimp only [B, c]; finiteness
  let WT (k : ℕ) := referencePlanar_torusSteinerWeight (I := Fin f ⊕ Fin 0) k κ
  obtain ⟨_, _, _, _, _, _, hp⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hT (k : ℕ) (hkw : w ≤ referencePlanar_side k) :
      ∃ μ, (∫⁻ x, WT k x ∂μ.variation) ≤ Kt*u ∧
        (∀ N, (∫⁻ x, WT k x ∂(μ-T k N).variation) ≤ c*θ^N) ∧
        (∀ N, ∀ᵐ x ∂(T k N).variation, x j = 0 ∧ ∀ i, ‖x i‖ ≤ referencePlanar_side k/2) := by
    let t := referencePlanar_side k / w
    have ht : 0 < t := div_pos (referencePlanar_side_pos k) hw
    let : Fact (0 < t) := ⟨ht⟩
    let : Fact (0 < w*t) := ⟨mul_pos hw ht⟩
    let v := referencePlanar_widthTorusPotential t w ht hw
    have ht1 : 1 ≤ t := (one_le_div hw).2 hkw
    have hs : w*t = referencePlanar_side k := mul_div_cancel₀ _ hw.ne'
    have hside : 1 ≤ w*t := by rw [hs]; exact referencePlanar_one_le_side k
    have hv := (hp t ht ht1).continuous
    obtain ⟨μ, hμ, hΔ⟩ := referenceUV_torusEndpointCoefficient_limit hf (w*t)
      (mul_pos hw ht) v κ ε ρ hk.le hε hρ (ENNReal.ofReal γ) B
      (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun N => ((HT w hw hlw hwh t ht ht1 hside N γ hγ.le le_rfl).1 0 N le_rfl (by simp)).2)
      (fun N => by
        convert (HT w hw hlw hwh t ht ht1 hside (N+1) γ hγ.le le_rfl).2 0 N 1 le_rfl (by simp)
          using 1
        simp only [B, ENNReal.ofReal_mul (show 0 ≤ 2*(K+d) by positivity),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4)]
        norm_num [ENNReal.ofReal_div_of_pos]) r Fin.elim0 α
    have hWT' : WT k = referenceUV_torusSteinerWeight (w*t) κ := by
      have transport (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (he : a = b) :
          @referenceUV_torusSteinerWeight (Fin f ⊕ Fin 0) _ a ⟨ha⟩ κ =
            @referenceUV_torusSteinerWeight (Fin f ⊕ Fin 0) _ b ⟨hb⟩ κ := by
        subst b
        rfl
      exact transport _ _ (referencePlanar_side_pos k) (mul_pos hw ht) hs.symm
    refine ⟨μ, ?_, fun N => ?_, fun N => ?_⟩
    · rw [hWT']
      simpa only [Kt, θ, u, pow_zero, mul_one] using hμ
    · rw [hWT']
      refine (hΔ N).trans_eq ?_
      simp only [c, θ, u, pow_zero, mul_one]
      ac_rfl
    · filter_upwards [referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r)
          (w*t) (mul_pos hw ht) v hv Fin.elim0 α N 0 N j,
        referencePlanar_torusCoefficient_central_ae (r := r)
          (w*t) (mul_pos hw ht) v hv Fin.elim0 α N 0 N j] with x hj hx
      exact ⟨hj, by simpa only [hs] using hx⟩
  classical
  let μT (k : ℕ) := if hkw : w ≤ referencePlanar_side k then (hT k hkw).choose else 0
  have hWT (k : ℕ) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : 1 ≤ WT k x :=
    let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
    referenceUV_torusSteinerWeight_one_le _ κ hk.le x
  let bP (N : ℕ) := cP*θ^N
  let bT (N : ℕ) := (4:ℝ≥0∞)*c*θ^N
  have hbT : (4:ℝ≥0∞)*c ≠ ⊤ := by finiteness
  have hTE (k N : ℕ) (hk' : w ≤ referencePlanar_side k) :
      ‖referenceTorus_localMoment (μT k) F - referenceTorus_localMoment (T k N) F‖ ≤
        (bT N).toReal := by
    rcases (hT k hk').choose_spec with ⟨hμbound, hΔ, hs⟩
    have hμ := ne_top_of_le_ne_top (show Kt*u ≠ ⊤ by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kt, B]; finiteness) hμbound
    rw [show μT k = (hT k hk').choose by simp [μT, hk']]
    set μ := (hT k hk').choose
    have hν : (∫⁻ x, WT k x ∂(T k N).variation) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (b := (∫⁻ x, WT k x ∂μ.variation) + c*θ^N)
        (by finiteness)
      have hm : (T k N).variation ≤ μ.variation + (μ-T k N).variation := by
        have h := VectorMeasure.variation_sub_le (μ := μ) (ν := μ-T k N)
        simpa only [sub_sub_cancel] using h
      refine (lintegral_mono' hm le_rfl).trans ?_
      rw [lintegral_add_measure]
      exact add_le_add_right (hΔ N) _
    have hae := referenceUV_ae_of_weightedVariationCutoff μ (T k) (WT k) (hWT k)
      c θ hc hθ hΔ _ hs
    have hW : ∀ᵐ x ∂(μ.variation + (T k N).variation), ‖F x‖ₑ ≤ 4 * WT k x := by
      rw [ae_add_measure_iff]
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      have H (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) (hx : x j = 0 ∧
          ∀ i, ‖x i‖ ≤ referencePlanar_side k/2) : ‖F x‖ₑ ≤ 4 * WT k x :=
        (referencePlanar_localTest_enorm_le_steinerWeight F hF _ (by positivity) x).trans
          (referencePlanar_centralSteinerWeight_le_torus j _ κ hk.le x hx.1 hx.2)
      exact ⟨hae.mono H, (hs N).mono H⟩
    have hmeas : Measurable (WT k) :=
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      referenceUV_torusSteinerWeight_measurable _ _
    have hmul (ν : Measure ((Fin f ⊕ Fin 0) → ℝ × ℝ)) :
        (∫⁻ x, 4 * WT k x ∂ν) = 4 * ∫⁻ x, WT k x ∂ν := lintegral_const_mul _ hmeas
    apply localMoment_error_of_weight μ (T k N) F hFm _ hW
    · rw [hmul]; finiteness
    · rw [hmul]; finiteness
    · dsimp [bT]; finiteness
    · rw [hmul]
      calc
        _ ≤ 4 * (c * θ^N) := mul_le_mul' le_rfl (hΔ N)
        _ = bT N := by dsimp [bT, c]; ac_rfl
  have hPE (N : ℕ) :
      ‖referenceTorus_localMoment (P N) F - referenceTorus_localMoment μP F‖ ≤
        (bP N).toReal := by
    have hν : (∫⁻ x, WP x ∂(P N).variation) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (b := (∫⁻ x, WP x ∂μP.variation) + cP*θ^N)
        (by finiteness)
      have hm : (P N).variation ≤ μP.variation + (μP-P N).variation := by
        have h := VectorMeasure.variation_sub_le (μ := μP) (ν := μP-P N)
        simpa only [sub_sub_cancel] using h
      refine (lintegral_mono' hm le_rfl).trans ?_
      rw [lintegral_add_measure]
      exact add_le_add_right (hDP N) _
    rw [norm_sub_rev]
    exact localMoment_error_of_weight μP (P N) F hFm WP
      (ae_of_all _ (referencePlanar_localTest_enorm_le_steinerWeight F hF _ hkP.le))
      hμP' hν _ (by dsimp [bP]; finiteness) (hDP N)
  have hWt := referencePlanar_side_tendsto.eventually_ge_atTop w
  refine ⟨μP, μT, hvar μP P WP (referencePlanar_steinerWeight_one_le _ hkP.le) cP hcP hDP,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk'
    rw [show μT k = (hT k hk').choose by simp [μT, hk']]
    exact hvar _ _ _ (hWT k) _ hc (hT k hk').choose_spec.2.1
  · have hlim (C : ℝ≥0∞) (hC : C ≠ ⊤) :
        Tendsto (fun N : ℕ => (C*θ^N).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hgeo C hC)
    exact cutoffTendsto_of_localErrors (fun k N => referenceTorus_localMoment (T k N) F)
      (fun N => referenceTorus_localMoment (P N) F) _ _ (fun N => (bT N).toReal)
      (fun N => (bP N).toReal) (hlim _ hbT) (hlim _ hcP)
      (fun N => referencePlanar_p115_matchingLocalMoment_tendsto w hw N hf α F hFm hF)
      (fun N => hWt.mono fun k hk' => hTE k N hk') hPE
  · have hfin : Kp*uP ≠ ⊤ := by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kp]; finiteness
    exact (hnorm μP WP _ hfin (by
      simpa only [Kp, θ, uP, pow_zero, mul_one] using hμP)
      (ae_of_all _ (referencePlanar_localTest_enorm_le_steinerWeight F hF _ hkP.le))).trans
      (hconvert Kp γP hγP (min_le_left _ _) (le_max_left _ _))
  · intro k hk'
    rw [show μT k = (hT k hk').choose by simp [μT, hk']]
    obtain ⟨hm, hΔ, hs⟩ := (hT k hk').choose_spec
    let μ := (hT k hk').choose
    have hae := referenceUV_ae_of_weightedVariationCutoff μ (T k) (WT k) (hWT k)
      c θ hc hθ hΔ _ hs
    have hW : ∀ᵐ x ∂μ.variation, ‖F x‖ₑ ≤ 4 * WT k x := by
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      exact hae.mono fun x hx =>
        (referencePlanar_localTest_enorm_le_steinerWeight F hF _ (by positivity) x).trans
          (referencePlanar_centralSteinerWeight_le_torus j _ κ hk.le x hx.1 hx.2)
    have hfin : (4*Kt)*u ≠ ⊤ := by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kt, B]; finiteness
    refine (hnorm μ (fun x => 4*WT k x) _ hfin ?_ hW).trans
      (hconvert (4*Kt) γ hγ (min_le_right _ _) (le_max_right _ _))
    have hmeas : Measurable (WT k) :=
      let : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      referenceUV_torusSteinerWeight_measurable _ _
    rw [lintegral_const_mul _ hmeas, mul_assoc]
    exact mul_le_mul' le_rfl hm
  · intro N
    refine (hPE N).trans ?_
    have hle : cP ≤ Kp*uP := by
      rw [show cP = (2*BP*(1-θ)⁻¹)*uP by dsimp [cP]; ac_rfl]
      exact mul_le_mul' (le_add_left le_rfl) le_rfl
    have hfin : Kp*uP ≠ ⊤ := by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kp]; finiteness
    rw [show (bP N).toReal = cP.toReal * (3/4 : ℝ)^N by
      simp [bP, θ, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div]]
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hfin hle).trans
      (hconvert Kp γP hγP (min_le_left _ _) (le_max_left _ _))) (by positivity)
  · intro k hk' N
    rw [norm_sub_rev]
    refine (hTE k N hk').trans ?_
    have hle : 4*c ≤ (4*Kt)*u := by
      calc
        4*c = 4*((2*B*(1-θ)⁻¹)*u) := by dsimp [c]; ac_rfl
        _ ≤ 4*(Kt*u) := mul_le_mul' le_rfl (mul_le_mul' (le_add_left le_rfl) le_rfl)
        _ = (4*Kt)*u := (mul_assoc _ _ _).symm
    have hfin : (4*Kt)*u ≠ ⊤ := by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kt, B]; finiteness
    rw [show (bT N).toReal = ((4:ℝ≥0∞)*c).toReal * (3/4 : ℝ)^N by
      simp [bT, θ, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div]]
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hfin hle).trans
      (hconvert (4*Kt) γ hγ (min_le_right _ _) (le_max_right _ _))) (by positivity)
  · refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    apply ne_top_of_le_ne_top hμP'
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le _ hkP.le)
  · intro k hk'
    rw [show μT k = (hT k hk').choose by simp [μT, hk']]
    have hfin : Kt*u ≠ ⊤ := by
      have := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      dsimp only [Kt, B]; finiteness
    refine ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hfin ?_)⟩
    rw [← lintegral_one]
    exact (lintegral_mono (hWT k)).trans (hT k hk').choose_spec.1

end TiltedIsing.Impl.RG
