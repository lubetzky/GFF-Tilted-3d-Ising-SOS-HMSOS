-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedL1
import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer
import Mathlib.Tactic

/-! # Tightness of the planar finite-cutoff coefficient family -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private def uniformVariationAndTails {X W : Type*} [MeasurableSpace X] [Norm X] [PseudoMetricSpace X]
    [Zero X] (U : W → VectorMeasure X ℂ) : Prop :=
  (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ w, (U w).variation univ ≤ B) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℕ, ∀ w,
      (U w).variation (Metric.closedBall 0 R)ᶜ ≤ η

private theorem uniformVariationAndTails_sum {X W I : Type*} [MeasurableSpace X]
    [Norm X] [PseudoMetricSpace X] [Zero X]
    (s : Finset I) (U : I → W → VectorMeasure X ℂ)
    (hU : ∀ i ∈ s, uniformVariationAndTails (U i)) :
    uniformVariationAndTails (fun w => ∑ i ∈ s, U i w) := by
  classical
  choose B hB hU₀ using fun i : s => (hU i i.property).1
  constructor
  · refine ⟨∑ i : s, B i, ENNReal.sum_ne_top.mpr (fun i _ => hB i), fun w => ?_⟩
    refine (VectorMeasure.variation_finsetSum_le s (fun i => U i w) univ).trans ?_
    rw [Measure.finsetSum_apply, ← Finset.sum_attach]
    exact Finset.sum_le_sum fun i _ => hU₀ i w
  · intro η hη
    let δ := η/(s.card+1 : ℕ)
    have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨hη.ne', by finiteness⟩
    choose R hR using fun i : s => (hU i i.property).2 δ hδ
    let N := Finset.univ.sup R
    refine ⟨N,fun w => ?_⟩
    have hmono (i : s) :
        (U i w).variation (Metric.closedBall 0 (N : ℝ))ᶜ ≤ δ := by
      refine (measure_mono (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall ?_))).trans (hR i w)
      exact_mod_cast (Finset.le_sup (f := R) (Finset.mem_univ i))
    refine (VectorMeasure.variation_finsetSum_le s (fun i => U i w) _).trans ?_
    rw [Measure.finsetSum_apply, ← Finset.sum_attach]
    refine (Finset.sum_le_sum fun i (_ : i ∈ s.attach) => hmono i).trans ?_
    simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hcast : ((s.card : ℕ) : ℝ≥0∞) ≤ (s.card+1 : ℕ) := by exact_mod_cast (Nat.le_succ s.card)
    refine (mul_le_mul' hcast (le_refl δ)).trans_eq ?_
    rw [show δ = η * ((s.card+1 : ℕ) : ℝ≥0∞)⁻¹ from rfl, mul_left_comm,
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one]

private theorem uniformVariationAndTails_smul {X W : Type*} [MeasurableSpace X]
    [Norm X] [PseudoMetricSpace X] [Zero X]
    (c : ℂ) (U : W → VectorMeasure X ℂ) (hU : uniformVariationAndTails U) :
    uniformVariationAndTails (fun w => c • U w) := by
  obtain ⟨⟨B,hB,h⟩,hT⟩ := hU
  constructor
  · exact ⟨‖c‖ₑ*B, ENNReal.mul_ne_top enorm_ne_top hB,fun w => by
      rw [VectorMeasure.variation_smul, Measure.smul_apply]; exact mul_le_mul' le_rfl (h w)⟩
  · intro η hη
    by_cases hc : c = 0
    · exact ⟨0,fun w => by simp [hc]⟩
    have hcn : ‖c‖ₑ ≠ 0 := fun hc₀ => hc (enorm_eq_zero.mp hc₀)
    obtain ⟨R,hR⟩ := hT (η/‖c‖ₑ) (ENNReal.div_pos_iff.mpr ⟨hη.ne',enorm_ne_top⟩)
    refine ⟨R,fun w => ?_⟩
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    exact (mul_le_mul' le_rfl (hR w)).trans_eq (by
      rw [div_eq_mul_inv, mul_left_comm]
      change η*(‖c‖ₑ*‖c‖ₑ⁻¹) = η
      rw [ENNReal.mul_inv_cancel hcn enorm_ne_top, mul_one])

private theorem uniformVariationAndTails_map {X Y W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Zero X] [Zero Y] [Norm X] [Norm Y]
    (U : W → VectorMeasure X ℂ) (hU : uniformVariationAndTails U)
    (F : X → Y) (hF : Measurable F)
    (hr : ∀ R : ℕ, ∃ N : ℕ, MapsTo F (Metric.closedBall 0 R) (Metric.closedBall 0 N))
    (hX : ∀ R : ℕ, MeasurableSet (Metric.closedBall (0 : X) R))
    (hY : ∀ R : ℕ, MeasurableSet (Metric.closedBall (0 : Y) R)) :
    uniformVariationAndTails (fun w => (U w).map F) := by
  obtain ⟨⟨B,hB,h⟩,hT⟩ := hU
  constructor
  · refine ⟨B,hB,fun w => (VectorMeasure.variation_map_le univ).trans ?_⟩
    rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ]
    exact h w
  · intro η hη
    obtain ⟨R,hR⟩ := hT η hη
    obtain ⟨N,hN⟩ := hr R
    refine ⟨N,fun w => (VectorMeasure.variation_map_le _).trans ?_⟩
    rw [Measure.map_apply hF (hY N).compl]
    exact (measure_mono (show F ⁻¹' (Metric.closedBall 0 (N : ℝ))ᶜ ⊆
      (Metric.closedBall 0 (R : ℝ))ᶜ from fun _ hx hxR => hx (hN hxR))).trans (hR w)

private theorem selected_plane_variation
    {r q f : ℕ} [Nonempty (Fin (r+q))] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    uniformVariationAndTails (fun w : Icc a b =>
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
        (nativeUVC3TopPlaneSelectedDensity t w h M χ s j)) := by
  let i := referenceUV_bareOutputSite s j
  let ν := referencePlanar_barePinnedMeasure i
  let P (w : Icc a b) := nativeUVC3TopPlaneSelectedDensity t w h M χ s j
  let side (k : ℕ) : {L : ℝ // 1 ≤ L} :=
    ⟨max (max 1 b) (referencePlanar_side k), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hside : Tendsto side atTop atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop R.val] with k hk
    exact hk.trans (le_max_right _ _)
  let hp (k : ℕ) : 0 < (side k).val := zero_lt_one.trans_le (side k).property
  let W (w : Icc a b) (k : ℕ) := nativeUVC3TopLiftedSelectedDensity t w (side k) (hp k) h M χ s j
  have hlim (w : Icc a b) (x : ReferenceUVBarePositions r q) :
      Tendsto (fun k => W w k x) atTop (𝓝 (P w x)) :=
    nativeUVC3TopLiftedSelectedDensity_tendsto ha hab (ha.trans_le w.property.1) side
      (fun _ => w.val) hside tendsto_const_nhds (Eventually.of_forall fun _ => w.property)
      t h M hh χ s j x
  obtain ⟨⟨C,hC,hbound⟩,hTail⟩ := nativeUVC3TopLiftedSelectedDensity_realPeriod_bounds ha hab t h M hh χ s j
  have hP (w : Icc a b) : Integrable (P w) ν :=
    (nativeUVC3TopLiftedSelectedDensity_L1_on_interval ha hab t h M hh χ s j).1 w w.property
  have hPbound (w : Icc a b) (x : ReferenceUVBarePositions r q) : ‖P w x‖ₑ ≤ C :=
    le_of_tendsto ((continuous_enorm.tendsto _).comp (hlim w x))
      (Eventually.of_forall fun k => hbound w w.property.1 w.property.2 (side k)
        (le_max_left _ _) (hp k) x)
  have hPtail : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℕ, ∀ w : Icc a b,
      (∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖P w x‖ₑ ∂ν) ≤ η := by
    intro η hη
    obtain ⟨R,hR⟩ := hTail η hη
    refine ⟨R,fun w => ?_⟩
    calc
      _ = ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, liminf (fun k => ‖W w k x‖ₑ) atTop ∂ν := by
        exact lintegral_congr fun x => ((continuous_enorm.tendsto _).comp (hlim w x)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖W w k x‖ₑ ∂ν) atTop := by
        apply lintegral_liminf_le'
        intro k
        have H := liftedSelectedDensity_regular t w (side k) (ha.trans_le w.property.1) (hp k)
          (w.property.2.trans ((le_max_right 1 b).trans (le_max_left _ _))) h M χ s j
        exact H.2.aestronglyMeasurable.enorm.restrict
      _ ≤ η := liminf_le_of_frequently_le' (Eventually.of_forall
        (fun k => hR w w.property.1 w.property.2 (side k) (le_max_left _ _) (hp k))).frequently
  constructor
  · obtain ⟨R,hR⟩ := hPtail 1 zero_lt_one
    refine ⟨C*ν (referencePlanar_boxConfigs R)+1,
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC
        (referencePlanar_barePinnedMeasure_boxConfigs_ne_top i R),ENNReal.one_ne_top⟩,fun w => ?_⟩
    rw [Measure.variation_withDensityᵥ (hP w), withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← lintegral_add_compl _ (referencePlanar_boxConfigs_measurableSet R)]
    refine add_le_add ((lintegral_mono fun x => hPbound w x).trans_eq ?_) (hR w)
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  · intro η hη
    obtain ⟨R,hR⟩ := hPtail η hη
    refine ⟨R,fun w => ?_⟩
    have he : referencePlanar_boxConfigs (r := r) (q := q) R = Metric.closedBall 0 (R : ℝ) := by
      rw [referencePlanar_boxConfigs, closedBall_pi _ (by positivity)]
      rfl
    rw [← he, Measure.variation_withDensityᵥ (hP w), withDensity_apply _
      (referencePlanar_boxConfigs_measurableSet R).compl]
    exact hR w

/-- The plane coefficients at fixed field, source and coupling orders
have bounded mass and uniformly vanishing position tails on compact
width intervals. This includes their complete signed collision strata. -/
theorem nativeUVC3TopPlaneCoefficient_variation_tight_on_interval
    {r q f : ℕ} [Nonempty (Fin (r+q))] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    let P (w : Icc a b) := nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j
    (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ w, (P w).variation univ ≤ B) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℕ, ∀ w,
      (P w).variation (Metric.closedBall 0 R)ᶜ ≤ η := by
  classical
  intro P
  have hordered (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
      uniformVariationAndTails (fun w : Icc a b =>
        nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M χ α j) := by
    unfold nativeUVC3TopPlaneOrderedCoefficient
    apply uniformVariationAndTails_smul
    apply uniformVariationAndTails_sum
    intro s _
    let F := referenceUV_reanchor j ∘ fun (x : ReferenceUVBarePositions r q) i =>
      x (referenceUV_bareOutputSite s i)
    have hF : Measurable F :=
      (referenceUV_reanchor_measurable j).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    refine uniformVariationAndTails_map _ (selected_plane_variation ha hab t h M hh χ s j) F hF
      (fun R => ⟨2*R,fun x hx => ?_⟩)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (fun _ => Metric.isClosed_closedBall.measurableSet)
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    exact (norm_sub_le _ _).trans (by
      have h₁ := (norm_le_pi_norm x (referenceUV_bareOutputSite s i)).trans hx
      have h₂ := (norm_le_pi_norm x (referenceUV_bareOutputSite s j)).trans hx
      change _ ≤ ((2*R : ℕ) : ℝ)
      push_cast
      linarith)
  change uniformVariationAndTails P
  unfold P nativeUVC3TopPlaneCoefficient referenceUV_symmetrizeCoefficient
  apply uniformVariationAndTails_smul
  apply uniformVariationAndTails_sum
  intro p _
  apply uniformVariationAndTails_sum
  intro k _
  apply uniformVariationAndTails_smul
  refine uniformVariationAndTails_map _ (hordered _ _ _) _
    (Measurable.of_eval fun _ => measurable_pi_apply _) (fun R => ⟨R,fun x hx => ?_⟩)
    (fun _ => Metric.isClosed_closedBall.measurableSet) (fun _ => Metric.isClosed_closedBall.measurableSet)
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_le_pi_norm x _).trans hx

end TiltedIsing.Impl.Reference
