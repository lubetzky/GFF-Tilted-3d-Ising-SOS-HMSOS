-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedKineticMoment
public import TiltedIsing.Impl.Reference.C3SeedKineticAxesRestart
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.GMT20UVKineticPlanarSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Native kinetic readout on the sampled seed's plane coefficients -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The native kinetic limit is the signed first-moment series of the
same two-leg coefficients that define the sampled ordinary seed.
The cutoff limits identify each order before the volume limit is taken. -/
theorem packet7C3Native_grad_tendsto_of_seedOrders_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {L : ℝ // 1 ≤ L}
    let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
    ∃ η > 0, ∀ (G : AdaptedInfraredCutoffData) (hWidth : packet7InitialRadius G / 2 ∈ K),
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      let w : K := ⟨c/2,hWidth⟩
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∀ (U₀ : (Fin 2 → Bool × Bool) → Side → ℕ → VectorMeasure X ℂ)
        (V₀ : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β (L : Side) top r,
          let hL := zero_lt_one.trans_le L.property
          let _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U₀ β L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
        (∀ β r, Tendsto (fun L : Side => VectorMeasure.etvDist (U₀ β L r) (V₀ β r))
          atTop (𝓝 0)) →
        ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < η → ∀ (ω : ℤˣ) (first : Bool),
          let χ := decide (ω = 1)
          let D' (x : X) := if first then (D x).swap else D x
          let J := ∑' r : ℕ, ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
            ∑ β : Fin 2 → Bool × Bool,
              if (β 0 = (χ, true) ∧ β 1 = (χ, false)) ∨
                  (β 0 = (χ, false) ∧ β 1 = (χ, true)) then
                twoPointFourierFirstMomentTwo ((V₀ β (r+1)).map D')
              else 0
          Tendsto (fun L : ℝ =>
            let grad := (finiteLocalValues c L
              (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad ω
            if first then grad.1 else grad.2) atTop (𝓝 J) := by
  intro Side X
  obtain ⟨γ,hγ,C,hC,H⟩ := nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop K hK hpos
  obtain ⟨ε,hε,HRestart⟩ := packet7C3Native_grad_hasSum_of_pinnedLimits_on_compact K hK hpos
  let A : ℝ := Fintype.card (Fin 2 → Bool × Bool) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨min (γ/2) ε, lt_min (half_pos hγ) hε, ?_⟩
  intro G hWidth c P w D U₀ V₀ hCut₀ hVol₀ g hg ω first χ D' J
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let s := c/2
  dsimp only at H
  choose U W hCut hVol hB using H
  have hPlane (β : Fin 2 → Bool × Bool) (r : ℕ) : V₀ β r = W β w r := by
    let sideNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
    let F (L : Side) (M : ℕ) :=
      let hL := zero_lt_one.trans_le L.property
      let _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    exact packet7C3Seed_plane_eq_of_iteratedCutoffLimits (atTop : Filter (Ici (1 : ℝ)))
      F (fun L => U₀ β L r) (fun L => U β w L r) (V₀ β r) (W β w r)
      (fun L => hCut₀ β L top r) (fun L => hCut β w L top r) (hVol₀ β r)
      ((hVol β w r).congr' (Eventually.of_forall fun _ => VectorMeasure.etvDist_comm _ _))
  simp only [J, hPlane]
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
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hD' : Measurable D' := by
    cases first
    · exact hD
    · exact continuous_swap.measurable.comp hD
  have hMap (μ : VectorMeasure X ℂ) : μ.map D' =
      if first then (μ.map D).map Prod.swap else μ.map D := by
    cases first
    · rfl
    · ext A hA
      change (μ.map (Prod.swap ∘ D)) A = ((μ.map D).map Prod.swap) A
      rw [VectorMeasure.map_apply _ (continuous_swap.measurable.comp hD) hA,
        VectorMeasure.map_apply _ continuous_swap.measurable hA,
        VectorMeasure.map_apply _ hD (continuous_swap.measurable hA)]
      rfl
  have hWeight (μ : VectorMeasure X ℂ) :
      (∫⁻ x : ℝ × ℝ, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ.map D').variation) ≤
        ∫⁻ x : ℝ × ℝ, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ.map D).variation := by
    rw [hMap]
    cases first
    · exact le_rfl
    · exact packet7C3TwoPointFourier_weight_map_swap_le (μ.map D)
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (χ, true) ∧ β 1 = (χ, false)) ∨ (β 0 = (χ, false) ∧ β 1 = (χ, true))
  classical
  let U' β (t : Side) r := ((U β w t (r+1)).map D')
  let W' β r := ((W β w (r+1)).map D')
  let b (r : ℕ) := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierFirstMomentTwo (W' β r) else 0
  let bT (t : Side) r := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierMeshTwo t.val (U' β t r) else 0
  have hU' (β : Fin 2 → Bool × Bool) (t : Side) (r : ℕ) :
      IsFiniteMeasure (U' β t r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(U' β t r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).1 t
    let finiteOriginal := h.1
    exact ⟨isFiniteMeasure_of_le (Measure.map D' (U β w t (r+1)).variation)
      VectorMeasure.variation_map_le,
      (hWeight _).trans h.2⟩
  have hW' (β : Fin 2 → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (W' β r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(W' β r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).2
    let finiteOriginal := h.1
    exact ⟨isFiniteMeasure_of_le (Measure.map D' (W β w (r+1)).variation)
      VectorMeasure.variation_map_le,
      (hWeight _).trans h.2⟩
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
      exact displacement_etvDist_le D' hD' _ _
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
  let majorant (r : ℕ) := P.sqrtDisc * A * (1/2 : ℝ)^(r+1)
  have hMajorant : Summable majorant := by
    exact (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).mul_left _)
  have hDom (r : ℕ) (x : ℂ) (hx : ‖x‖ ≤ A/γ^(r+1)) :
      ‖((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) * x‖ ≤ majorant r := by
    have hs' : ‖g / (P.discriminant : ℂ)‖ / γ ≤ 1/2 :=
      (div_le_iff₀ hγ).mpr (hg.le.trans
        ((min_le_left _ _).trans_eq (by ring : γ/2 = (1/2)*γ)))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
    calc
      _ ≤ (‖g / (P.discriminant : ℂ)‖^(r+1) * P.sqrtDisc) * (A/γ^(r+1)) :=
        mul_le_mul_of_nonneg_left hx (by positivity [P.sqrtDisc_pos])
      _ = P.sqrtDisc * A * (‖g / (P.discriminant : ℂ)‖/γ)^(r+1) := by rw [div_pow]; ring
      _ ≤ majorant r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs' _) (mul_nonneg P.sqrtDisc_pos.le hA)
  have hSeries := tendsto_tsum_of_dominated_convergence hMajorant (fun r =>
    ((hLimitOrder r).comp hT).const_mul ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)))
    (Eventually.of_forall fun L r => hDom r _ (hbT (T L) r))
  refine hSeries.congr' ?_
  let N : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
  have hMode : ∀ᶠ L : ℝ in atTop, ∀ n ∈ N, n ∈ irModes c L :=
    (N.eventually_all).mpr fun n _ => wardKinetic_mode_eventually c (by linarith) n
  filter_upwards [hTeq,hMode,eventually_gt_atTop (0 : ℝ)] with L hTL hML hL
  let periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  let t : Side := ⟨s*L, hTL.2⟩
  have ht : T L = t := Subtype.ext hTL.1
  have h := HRestart G hWidth L hL hs hTL.2 k hk top (hTop L hL) hML ω first
    (fun β r => U β w t (r+1)) (fun β r => ((hB β w (r+1) (by omega)).1 t).1)
    (fun β r => hCut β w t top (r+1)) g (hg.trans_le (min_le_right _ _))
  simp only [Function.comp_apply, ht]
  change (∑' r : ℕ, ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
    (∑ β, if keep β then twoPointFourierMeshTwo (s*L) ((U β w t (r+1)).map D') else 0)) = _
  simp only [hMap]
  exact h.tsum_eq

end TiltedIsing.Impl.Reference
