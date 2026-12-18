-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftWeightedLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import TiltedIsing.Impl.Reference.C3WardUVKineticMoment

/-! # UV cutoff limit of the actual incoming auxiliary ratio -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At sufficiently large fixed physical periods, the scale-zero auxiliary
ratio has a UV cutoff limit. These limits tend to the native scale-zero
ratio on the same compact-width disc. -/
theorem finiteWindow_zAt_zero_cutoff_then_period_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
        ∃ Z : ℝ → ℂ, (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L))) ∧
          Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) 0)) := by
  classical
  obtain ⟨γ₁,hγ₁,H₁⟩ := finiteWindow_liftQuadraticMoment_tail_on_compact K hK hpos
  obtain ⟨γ₂,hγ₂,H₂⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  refine ⟨min γ₁ γ₂,lt_min hγ₁ hγ₂,?_⟩
  intro D hWidth g hg
  obtain ⟨M,hM,hSum,hWindow⟩ := H₁ D hWidth
  have hSummable := hSum g (hg.trans_le (min_le_left _ _))
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := hpos hWidth
  have hLarge : ∀ᶠ L : ℝ in atTop, 1 ≤ s*L :=
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 1
  have hCut : ∀ᶠ L : ℝ in atTop, ∃ z : ℂ, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 z) := by
    filter_upwards [hWindow,hLarge,eventually_ge_atTop (1 : ℝ)] with L hWindow hSize hL
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    have hd : Measurable d := by
      unfold d
      fun_prop
    let μ (r : ℕ) (β : Fin 2 → Bool × Bool) (N : ℕ) :=
      (lift (w N) r Fin.elim0 β (.inl 0)).plane.map d
    have hMass : ∀ᶠ N : ℕ in atTop, ∀ r β,
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ r β N).variation) ≤ ENNReal.ofReal (M r) :=
      (hWindow (w 0).pos).mono fun _ h r β => h r β (.inl 0)
    have hMom (r : ℕ) (β : Fin 2 → Bool × Bool) :
        ∃ v : ℂ, Tendsto (fun N => twoPointFourierFirstMomentTwo (μ r β N)) atTop (𝓝 v) := by
      by_cases hr : 0 < r
      · obtain ⟨U,_,_,hU⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_etvDist
          D hL hSize r 2 hr le_rfl even_two β (.inl 0)
        let V := (((2 : ℕ) : ℂ)⁻¹ • ∑ k, (treeLift L k (U k)).map
          (referenceUV_reanchor (.inl 0))).map d
        have hVar : Tendsto (fun N => VectorMeasure.etvDist (μ r β N) V) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
            (fun _ => zero_le) (fun N => ?_)
          unfold μ V VectorMeasure.etvDist
          have hm (A B : VM 2 0) : (A-B).map d = A.map d - B.map d :=
            map_sub (VectorMeasure.mapGm d) A B
          rw [← hm]
          exact (VectorMeasure.variation_map_le (φ := d) univ).trans_eq
            (by rw [Measure.map_apply hd MeasurableSet.univ, preimage_univ])
        have hFin (N : ℕ) : IsFiniteMeasure (μ r β N).variation := by
          let := quadraticLift_finite (w N) r hL β
          exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
        obtain ⟨N,hN⟩ := (hVar.eventually_lt_const ENNReal.zero_lt_top).exists
        let := hFin N
        let : IsFiniteMeasure V.variation :=
          finiteVariation_of_etvDist_lt_top _ (μ r β N) (by rwa [VectorMeasure.etvDist_comm])
        have hV := displacementSq_lintegral_le_of_etvDist (μ r β) V
          (fun x => ‖x‖) continuous_norm.measurable (ENNReal.ofReal (M r)) hVar
          (hMass.mono fun N h => by
            apply le_trans (b := ∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ r β N).variation) _ (h r β)
            apply lintegral_mono
            intro x
            change ENNReal.ofReal ‖x‖ ^ 2 ≤ 1 + ENNReal.ofReal (‖x‖^2)
            rw [← ENNReal.ofReal_pow (norm_nonneg _)]
            exact le_add_of_nonneg_left zero_le)
        simp only [← ENNReal.ofReal_pow (norm_nonneg _)] at hV
        have hVI : Integrable (fun x => ‖x‖^2) V.variation := by
          refine ⟨(continuous_norm.pow 2).aestronglyMeasurable,?_⟩
          change (∫⁻ x, ‖‖x‖^2‖ₑ ∂V.variation) < ⊤
          simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
          exact hV.trans_lt ENNReal.ofReal_lt_top
        have hVB : (∫ x, ‖x‖^2 ∂V.variation) ≤ M r := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
            (continuous_norm.pow 2).aestronglyMeasurable]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq (ENNReal.toReal_ofReal (hM r))
        refine ⟨_,twoPointFourierFirstMomentTwo_tendsto_of_etvDist (μ r β) V hVI
          (add_nonneg (hM r) (hM r)) ?_ hVar⟩
        filter_upwards [hMass] with N h
        let := hFin N
        have hμ := wardKinetic_second_moment (μ r β N) (hM r) (h r β)
        exact ⟨inferInstance,hμ.1,add_le_add hμ.2 hVB⟩
      · have hzero (N : ℕ) : μ r β N = 0 := by
          change (lift (w N) r Fin.elim0 β (.inl 0)).plane.map d = 0
          rw [finiteWindow_ordinaryLift_eq_zero_of_degree_gt _ _ (by omega), VectorMeasure.map_zero]
        exact ⟨_, tendsto_const_nhds.congr fun N => congrArg twoPointFourierFirstMomentTwo (hzero N).symm⟩
    choose v hv using hMom
    let keep (β : Fin 2 → Bool × Bool) :=
      (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
        (β 0 = (true,false) ∧ β 1 = (true,true))
    let F (N r : ℕ) := (g : ℂ)^r *
      ∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β N) else 0
    let A (r : ℕ) := (g : ℂ)^r * ∑ β, if keep β then v r β else 0
    have hOrder (r : ℕ) : Tendsto (fun N => F N r) atTop (𝓝 (A r)) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro β _
      by_cases h : keep β
      · simpa only [ite_eq_left h] using hv r β
      · simp only [ite_eq_right h, tendsto_const_nhds]
    let card := (Fintype.card (Fin 2 → Bool × Bool) : ℝ)
    have hDom : ∀ᶠ N : ℕ in atTop, ∀ r, ‖F N r‖ ≤ card * (‖(g : ℂ)‖^r * M r) := by
      filter_upwards [hMass] with N h r
      have hb (β : Fin 2 → Bool × Bool) :
          ‖if keep β then twoPointFourierFirstMomentTwo (μ r β N) else 0‖ ≤ M r := by
        split_ifs
        · exact wardKinetic_firstMoment_bound _ (hM r) (h r β)
        · simpa only [norm_zero] using hM r
      have hB : ‖∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β N) else 0‖ ≤ card * M r := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => hb β).trans_eq ?_)
        simp [card, nsmul_eq_mul]
      rw [show F N r = (g : ℂ)^r * _ from rfl, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
    let P := packet7C3Parameters D
    have hTotal := (tendsto_tsum_of_dominated_convergence
      (hSummable.mul_left card) hOrder hDom).div_const (P.sqrtDisc : ℂ)
    refine ⟨_, fun hL' => hTotal.congr' ?_⟩
    filter_upwards [hMass] with N h
    have hFin (r β) := quadraticLift_finite (w N) r hL β
    have hSeed := (eventually_gt_atTop (0 : ℝ)).mono fun B hB =>
      finiteWindowSeed_pairSummable_of_displacementMass (w N) g M hM hSummable hFin h hB
    exact (finiteWindowSeed_zAt_zero_eq_of_pairSums_and_displacementMass
      (w N) g M hM hSummable hSeed hFin h).symm
  let Z (L : ℝ) := if h : ∃ z : ℂ, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 z)
    then h.choose else 0
  have hZ : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g 0) atTop (𝓝 (Z L)) := by
    filter_upwards [hCut] with L h
    simpa only [Z, dite_eq_left h] using h.choose_spec
  refine ⟨Z,hZ,Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hZ,H₂ D hWidth g (hg.trans_le (min_le_right _ _)) (ε/2) (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with L ht hNear hL
  rw [dist_eq_norm]
  have h := le_of_tendsto (((ht hL).sub tendsto_const_nhds).norm)
    ((hNear hL).mono fun _ h => h.le)
  exact h.trans_lt (half_lt_self hε)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
