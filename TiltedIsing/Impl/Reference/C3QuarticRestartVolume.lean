-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticPlanePair
import TiltedIsing.Impl.Reference.C3QuarticPinnedRestart
import TiltedIsing.Impl.Reference.C3QuarticCompactCoefficients
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # The plane quartic of the actual scale-zero C.3 restart -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- Compact Gaussian widths and a positive discriminant floor give one disc
for the actual raw quartic and a uniform quadratic remainder from its unit linear term. -/
theorem packet7C3WardUVRestart_quartic_tendsto_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d : ℝ) (hd : 0 < d) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧
      ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let P := packet7C3Parameters G
        let c := packet7InitialRadius G
        d ≤ P.discriminant →
        ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 R) ∧ Q 0 = 0 ∧ HasDerivAt Q 1 0 ∧
          ∀ g ∈ ball (0 : ℂ) R,
            Tendsto (fun L : ℝ =>
              quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
              atTop (𝓝 (Q g)) ∧
            ‖Q g - g‖ ≤ B * ‖g‖^2 := by
  classical
  obtain ⟨γ,hγ,H⟩ := nativeUVC3Top_ordinaryQuarticLimits_on_compact_allTop K hK hpos
  obtain ⟨ε,hε,HRestart⟩ := packet7C3WardUVRestart_quartic_hasSum_of_pinnedLimits_on_compact K hK hpos
  dsimp only at H
  choose U V A hA hCut hVol hMass using H
  obtain ⟨L₀,hL₀⟩ := (wardKinetic_mode_eventually 1 zero_lt_one (0,0)).exists
  let sign (β : Fin 4 → Bool × Bool) := packet7C3QuarticLabelSign 1 L₀ (0,0) hL₀ β
  let C : ℝ := ∑ β : Fin 4 → Bool × Bool, ‖sign β‖ * (A β).toReal
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let R₀ := min (γ/2) ε * d
  have hR₀ : 0 < R₀ := mul_pos (lt_min (half_pos hγ) hε) hd
  let majorant (r : ℕ) := (C / (d*γ^2)) * (1/2 : ℝ)^r
  have hMajorant : Summable majorant :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  refine ⟨R₀, (∑' r, majorant r), hR₀, tsum_nonneg (fun r => by dsimp only [majorant]; positivity), ?_⟩
  intro G hWidth P c hFloor
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let s := c/2
  let w : K := ⟨s,hWidth⟩
  let Side := {T : ℝ // 1 ≤ T}
  let T (L : ℝ) : Side := ⟨max 1 (s*L), le_max_left _ _⟩
  have hT : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a.val/s)] with L hL
    have ht : a.val ≤ s*L := by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL
    exact ht.trans (le_max_right _ _)
  have hTv : Tendsto (fun L : ℝ => (T L).val) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [hT.eventually_ge_atTop (⟨max 1 t, le_max_left _ _⟩ : Side)] with L hL
    exact (le_max_right _ _).trans hL
  have hTeq : ∀ᶠ L : ℝ in atTop, (T L).val = s*L ∧ 1 ≤ s*L := by
    filter_upwards [eventually_ge_atTop (1/s)] with L hL
    have hside : 1 ≤ s*L := by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL
    exact ⟨max_eq_right hside,hside⟩
  have hMode := wardKinetic_mode_eventually c (by linarith : 0 < c) (0,0)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  let bT (L : ℝ) (r : ℕ) := ∑ β : Fin 4 → Bool × Bool, sign β *
    ∫ᵛ x, packet7C3QuarticFourierPhase (T L).val (0,0) (fun i => (β i).2) x ∂[B; U β w (T L) (r+2)]
  let b (r : ℕ) := ∑ β : Fin 4 → Bool × Bool, sign β * (V β w (r+2)) univ
  have hLimit (r : ℕ) : Tendsto (fun L : ℝ => bT L r) atTop (𝓝 (b r)) := by
    apply tendsto_finsetSum
    intro β _
    have := (hVol β w (r+2) (by omega)).1
    have ht := packet7C3QuarticPhase_pair_tendsto_mass (fun L : ℝ => (T L).val) hTv
      (0,0) (fun i => (β i).2) (fun L => U β w (T L) (r+2)) (V β w (r+2))
      (Eventually.of_forall fun L => (hCut β w (T L) top (r+2) (by omega)).1)
      ((hVol β w (r+2) (by omega)).2.comp hT)
    exact ht.const_mul _
  have hbT (L : ℝ) (r : ℕ) : ‖bT L r‖ ≤ C/γ^(r+2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun β _ => ?_
    have := (hCut β w (T L) top (r+2) (by omega)).1
    let μ := U β w (T L) (r+2)
    have hBound : μ.variation.real univ ≤ (A β).toReal / γ^(r+2) := by
      have h := ENNReal.toReal_mono (ENNReal.div_ne_top (hA β)
        (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne')) (hMass β w (T L) (r+2) (by omega))
      simpa only [Measure.real_def, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le] using h
    rw [norm_mul, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := B) (C := 1) ?_).trans ?_
    · exact Eventually.of_forall fun x => (quarticPhase_norm (T L).val (0,0) (fun i => (β i).2) x).le
    · exact ((mul_le_of_le_one_left (by positivity) (by simpa only [one_mul] using hB))).trans hBound
  have hb (r : ℕ) : ‖b r‖ ≤ C/γ^(r+2) :=
    le_of_tendsto (hLimit r).norm (Eventually.of_forall fun L => hbT L r)
  let Δ : ℂ := P.discriminant
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  have hdΔ : d ≤ ‖Δ‖ := hFloor.trans_eq (Complex.norm_of_nonneg P.discriminant_pos.le).symm
  have hMin (g : ℂ) (hg : g ∈ ball 0 R₀) : ‖g / Δ‖ < min (γ/2) ε := by
    rw [norm_div, div_lt_iff₀ hΔ]
    exact ((mem_ball_zero_iff.mp hg).trans_le
      (mul_le_mul_of_nonneg_left hdΔ (lt_min (half_pos hγ) hε).le))
  have hDom (g : ℂ) (hg : g ∈ ball 0 R₀) (r : ℕ) (x : ℂ) (hx : ‖x‖ ≤ C/γ^(r+2)) :
      ‖((g/Δ)^r / Δ) * x‖ ≤ majorant r := by
    have hs' : ‖g/Δ‖ / γ ≤ 1/2 := (div_le_iff₀ hγ).mpr
      ((hMin g hg).le.trans ((min_le_left _ _).trans_eq (by ring : γ/2 = (1/2)*γ)))
    rw [norm_mul, norm_div, norm_pow]
    calc
      _ ≤ ‖g/Δ‖^r / ‖Δ‖ * (C/γ^(r+2)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (C / (‖Δ‖ * γ^2)) * (‖g/Δ‖ / γ)^r := by rw [pow_add, div_pow]; ring
      _ ≤ (C / (‖Δ‖ * γ^2)) * (1/2 : ℝ)^r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs' _) (by positivity)
      _ ≤ majorant r := by
        dsimp only [majorant]
        gcongr
  let F (r : ℕ) (g : ℂ) := ((g/Δ)^r / Δ) * b r
  let H (g : ℂ) := ∑' r, F r g
  let Q (g : ℂ) := g + g^2 * H g
  have hF (r : ℕ) : AnalyticOnNhd ℂ (F r) (ball 0 R₀) := fun _ _ =>
    (((analyticAt_id.div_const (c := Δ)).pow r).div_const (c := Δ)).mul analyticAt_const
  have hH : AnalyticOnNhd ℂ H (ball 0 R₀) := by
    have hC := (tendstoUniformlyOn_tsum_nat (f := F) hMajorant
      (fun r g hg => hDom g hg r _ (hb r))).tendstoLocallyUniformlyOn
    have hD : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun g => ∑ r ∈ Finset.range n, F r g) (ball 0 R₀) :=
      Eventually.of_forall fun n => ((Finset.range n).analyticOnNhd_fun_sum fun r _ => hF r).differentiableOn
    exact (hC.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball
  have hH₀ := hH 0 (mem_ball_self hR₀)
  have hQ (g : ℂ) : g ∈ ball 0 R₀ → AnalyticAt ℂ Q g := fun hg =>
    analyticAt_id.add ((analyticAt_id.pow 2).mul (hH g hg))
  refine ⟨Q,hQ,by simp [Q],?_,?_⟩
  · have h := (hasDerivAt_id (0 : ℂ)).add (((hasDerivAt_id (0 : ℂ)).pow 2).mul hH₀.differentiableAt.hasDerivAt)
    change HasDerivAt (id + id ^ 2 * H) 1 0
    simpa using h
  have hVolume (g : ℂ) (hg : g ∈ ball 0 R₀) :
      Tendsto (fun L : ℝ =>
        quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
        atTop (𝓝 (Q g)) := by
    have hSeries := tendsto_tsum_of_dominated_convergence hMajorant (fun r =>
      (hLimit r).const_mul ((g/Δ)^r / Δ)) (Eventually.of_forall fun L r => hDom g hg r _ (hbT L r))
    refine ((hSeries.const_mul (g^2)).const_add g).congr' ?_
    filter_upwards [hTeq,hMode,eventually_gt_atTop (0 : ℝ)] with L hTL hn hL
    let periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    let t : Side := ⟨s*L, hTL.2⟩
    have ht : T L = t := Subtype.ext hTL.1
    let U' β r := U β w t (r+1)
    have hUf β r := (hCut β w t top (r+1) (by omega)).1
    have hUc β r := (hCut β w t top (r+1) (by omega)).2
    have h := HRestart G hWidth L hL hs hTL.2 k hk top (hTop L hL) hn U' hUf hUc g
      ((hMin g hg).trans_le (min_le_right _ _))
    have hFirst := packet7C3WardUVRestart_quartic_first_pinned G L hL hs hTL.2 k hk top
      (hTop L hL) hn (fun β => U' β 0) (fun β => hUf β 0) (fun β => hUc β 0)
    let coeff r := ((g/Δ)^(r+1)*Δ) *
      ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (U' β r)
    have h0 : coeff 0 = g := by
      unfold coeff
      rw [hFirst, mul_one, zero_add, pow_one, div_mul_cancel₀ _ (norm_pos_iff.mp hΔ)]
    have hco (r : ℕ) : coeff (r+1) = g^2 * (((g/Δ)^r / Δ) * bT L r) := by
      have hSign β : packet7C3QuarticLabelSign c L (0,0) hn β = sign β :=
        packet7C3QuarticLabelSign_eq c L 1 L₀ (0,0) (0,0) hn hL₀ β
      have hIndex : r+1+1 = r+2 := by omega
      have hPair : (∑ β, packet7C3QuarticPinnedTest c L (s*L) (0,0) hn β (U' β (r+1))) =
          bT L r := by
        simp only [packet7C3QuarticPinnedTest, hSign, U', hIndex, bT, ht, t, B]
      have hScale : (g/Δ)^(r+1+1)*Δ = g^2 * ((g/Δ)^r / Δ) := by
        rw [hIndex, pow_add]
        field_simp [(norm_pos_iff.mp hΔ)]
      unfold coeff
      rw [hPair, hScale, mul_assoc]
    change g + g^2 * (∑' r, ((g/Δ)^r / Δ) * bT L r) = _
    rw [← h.tsum_eq]
    change g + g^2 * (∑' r, ((g/Δ)^r / Δ) * bT L r) = ∑' r, coeff r
    have hsCoeff : Summable coeff := h.summable
    rw [tsum_eq_zero_add' (f := coeff) ((summable_nat_add_iff 1).mpr hsCoeff), h0, ← tsum_mul_left]
    congr 1
    exact tsum_congr (fun r => (hco r).symm)

  intro g hg
  refine ⟨hVolume g hg,?_⟩
  have hBound r : ‖F r g‖ ≤ majorant r := hDom g hg r _ (hb r)
  have hSum := hMajorant.of_nonneg_of_le (fun r => norm_nonneg (F r g)) hBound
  have hHBound : ‖H g‖ ≤ ∑' r, majorant r :=
    (norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_tsum hBound hMajorant)
  rw [show Q g - g = g^2 * H g by unfold Q; ring, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hHBound (sq_nonneg _)

/-- The raw quartic jet of the native UV restart tends to a holomorphic
plane jet with unit linear coefficient. The radius precedes the
physical period. -/
theorem packet7C3WardUVRestart_quartic_tendsto_on_disc
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ R > 0, ∃ Q : ℂ → ℂ,
      AnalyticOnNhd ℂ Q (ball 0 R) ∧ Q 0 = 0 ∧ HasDerivAt Q 1 0 ∧
      ∀ g ∈ ball (0 : ℂ) R, Tendsto (fun L : ℝ =>
        quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
        atTop (𝓝 (Q g)) := by
  intro P c
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R,B,hR,hB,H⟩ := packet7C3WardUVRestart_quartic_tendsto_on_compact
    {c/2} isCompact_singleton (singleton_subset_iff.mpr hs) P.discriminant P.discriminant_pos
  obtain ⟨Q,hQ,hQ₀,hD,hJet⟩ := H G rfl le_rfl
  exact ⟨R,hR,Q,hQ,hQ₀,hD,fun g hg => (hJet g hg).1⟩

/-- Compact widths and a discriminant floor give one disc for the actual
outgoing normalized quartic. Its derivative is one and its value is bounded
linearly in the physical coupling, uniformly on this disc. -/
theorem packet7C3ComplexQuartic_zeroStop_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d : ℝ) (hd : 0 < d) :
    ∃ R A : ℝ, 0 < R ∧ 0 ≤ A ∧
      ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        d ≤ (packet7C3Parameters G).discriminant →
        AnalyticOnNhd ℂ (packet7C3ComplexQuartic G 0) (ball 0 R) ∧
          HasDerivAt (packet7C3ComplexQuartic G 0) 1 0 ∧
          ∀ g ∈ ball (0 : ℂ) R, ‖packet7C3ComplexQuartic G 0 g‖ ≤ A * ‖g‖ := by
  obtain ⟨R,B,hR,hB,HQ⟩ := packet7C3WardUVRestart_quartic_tendsto_on_compact K hK hpos d hd
  obtain ⟨R',B',hR',hB',HJ⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_compact K hK hpos d hd
  let R₀ := min R R'
  have hR₀ : 0 < R₀ := lt_min hR hR'
  refine ⟨R₀,4*(1+B*R),hR₀,by positivity,?_⟩
  intro G hW hFloor
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
  obtain ⟨Q,hQ,hQ0,hQDeriv,hVol⟩ := HQ G hW hFloor
  obtain ⟨J,hJ0,hJ,hJet⟩ := HJ G hW hFloor
  let D (g : ℂ) := 1 - J g / (P.sqrtDisc : ℂ)
  let F (g : ℂ) := Q g / D g^2
  have hD (g : ℂ) (hg : g ∈ ball 0 R') :
      D g = 1 + P.scalarRatio (limitLocalValues c (V g)) := by
    change 1 - J g / (P.sqrtDisc : ℂ) =
      1 + (-(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2))) /
        (P.sqrtDisc : ℂ)
    rw [(hJet g hg).1.limUnder_eq, neg_div, sub_eq_add_neg]
  have hDLower (g : ℂ) (hg : g ∈ ball 0 R') : 1/2 ≤ ‖D g‖ := by
    rw [hD g hg]
    let z := P.scalarRatio (limitLocalValues c (V g))
    have h := norm_sub_le (1+z) z
    rw [add_sub_cancel_right, norm_one] at h
    have hz : ‖z‖ ≤ 1/2 := (hJet g hg).2.2
    linarith only [h,hz]
  have hne (g : ℂ) (hg : g ∈ ball 0 R') : D g ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le (hDLower g hg))
  have hEq : Set.EqOn F (packet7C3ComplexQuartic G 0) (ball 0 R₀) := by
    intro g hg
    have hgR := ball_subset_ball (min_le_left R R') hg
    have hgJ := ball_subset_ball (min_le_right R R') hg
    change Q g / D g^2 = (limUnder atTop fun L : ℝ => quarticKernel c L (V g L)) /
      (1 + P.scalarRatio (limitLocalValues c (V g)))^2
    rw [(hVol g hgR).1.limUnder_eq, hD g hgJ]
  have hDA : AnalyticOnNhd ℂ D (ball 0 R') :=
    fun g hg => analyticAt_const.sub ((hJ g hg).div_const (c := (P.sqrtDisc : ℂ)))
  have hFA : AnalyticOnNhd ℂ F (ball 0 R₀) := by
    intro g hg
    have hgR := ball_subset_ball (min_le_left R R') hg
    have hgJ := ball_subset_ball (min_le_right R R') hg
    exact (hQ g hgR).div ((hDA g hgJ).pow 2) (pow_ne_zero _ (hne g hgJ))
  have hFDeriv : HasDerivAt F 1 0 := by
    have hD0 : D 0 = 1 := by simp [D, hJ0]
    have h := hQDeriv.fun_div ((hDA 0 (mem_ball_self hR')).differentiableAt.hasDerivAt.fun_pow 2)
      (pow_ne_zero _ (hne 0 (mem_ball_self hR')))
    simpa [F, hD0, hQ0] using h
  refine ⟨?_,hFDeriv.congr_of_eventuallyEq ?_,?_⟩
  · intro g hg
    apply (hFA g hg).congr
    filter_upwards [isOpen_ball.mem_nhds hg] with g' hg'
    exact hEq hg'
  · filter_upwards [ball_mem_nhds (0 : ℂ) hR₀] with g hg
    exact (hEq hg).symm

  · intro g hg
    have hgR := ball_subset_ball (min_le_left R R') hg
    have hgJ := ball_subset_ball (min_le_right R R') hg
    have hQg : ‖Q g‖ ≤ (1+B*R) * ‖g‖ := by
      calc
        ‖Q g‖ = ‖(Q g - g) + g‖ := by rw [sub_add_cancel]
        _ ≤ ‖Q g - g‖ + ‖g‖ := norm_add_le _ _
        _ ≤ B * ‖g‖^2 + ‖g‖ := add_le_add (hVol g hgR).2 le_rfl
        _ ≤ B * (R * ‖g‖) + ‖g‖ := by
          rw [sq]
          gcongr
          exact (mem_ball_zero_iff.mp hgR).le
        _ = _ := by ring
    rw [← hEq hg]
    change ‖Q g / (D g)^2‖ ≤ _
    rw [norm_div, norm_pow]
    calc
      _ ≤ ((1+B*R)*‖g‖)/‖D g‖^2 := div_le_div_of_nonneg_right hQg (sq_nonneg _)
      _ ≤ ((1+B*R)*‖g‖)/(1/2 : ℝ)^2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
        exact pow_le_pow_left₀ (by norm_num) (hDLower g hgJ) _
      _ = _ := by ring

/-- The actual outgoing normalized quartic at the first stop is analytic
on a chart-local disc and its derivative at zero is one. The divisor is
the kinetic ratio of the same cutoff-removed restart. -/
theorem packet7C3ComplexQuartic_zeroStop_analytic
    (G : AdaptedInfraredCutoffData) :
    ∃ R > 0, AnalyticOnNhd ℂ (packet7C3ComplexQuartic G 0) (ball 0 R) ∧
      HasDerivAt (packet7C3ComplexQuartic G 0) 1 0 := by
  let s := packet7InitialRadius G / 2
  let P := packet7C3Parameters G
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R,A,hR,hA,H⟩ := packet7C3ComplexQuartic_zeroStop_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs) P.discriminant P.discriminant_pos
  exact ⟨R,hR,(H G rfl le_rfl).1,(H G rfl le_rfl).2.1⟩

end TiltedIsing.Impl.Reference
