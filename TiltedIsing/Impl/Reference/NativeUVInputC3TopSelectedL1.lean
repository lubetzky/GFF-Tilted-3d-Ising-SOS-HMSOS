-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectionTails
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopLiftedCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedPlane
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # Uniform L¹ comparison of the finite-cutoff densities

The compact-width quantifier is proved by a subsequence of widths
of any putative counterexample sequence. Both densities then have
the same L¹ limit, using their common integrable position tails.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem centralDensity_regular {r q : ℕ}
    (L : ℝ) (k : Fin (2*r+q)) (F : ReferenceUVBarePositions r q → ℂ) (hF : Continuous F) :
    let G := (referencePlanar_centralConfigs L k).indicator F
    Measurable G ∧ Integrable G (referencePlanar_barePinnedMeasure k) := by
  dsimp only
  have hcell : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L k) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hi := referencePlanar_torusPinned_integrable L k F hF
  rw [referencePlanar_torusPinned_eq_restrict] at hi
  exact ⟨hF.measurable.indicator hcell, (integrable_indicator_iff hcell).mpr hi⟩

private theorem liftedSelectedDensity_regular
    {r q f : ℕ} [Nonempty (Fin (r+q))] (t : NativeUVC3TopDilation)
    (w L : ℝ) (hw : 0 < w) (hL : 0 < L) (hwL : w ≤ L)
    (h M : ℕ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) :
    let f := nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j
    Measurable f ∧ Integrable f (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) := by
  dsimp only
  have hpot : Continuous (referencePlanar_barePotential (r := r) (q := q)
        (referencePlanar_widthPeriodicLift w L)) := by
    unfold referencePlanar_barePotential
    exact continuous_finsetProd _ fun i _ =>
      (referencePlanar_widthPotentialLine_continuous w L hw hwL).comp
        ((continuous_apply _).sub (continuous_apply _))
  have hlog : Continuous ((referencePlanar_bareSelection χ s j).bandLogDensity
      (nativeUVC3TopSpatialBand L hL t h M)) := by
    unfold referencePlanar_bareSelection
    exact topBandLogDensity_continuous L hL 1 (fun _ => 0) t h M χ s j
  let Q : ReferenceUVBarePositions r q → ℂ := fun x =>
    referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity (nativeUVC3TopSpatialBand L hL t h M) x
  have hQ : Continuous Q := hpot.mul hlog
  have he : nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j =
      (referencePlanar_centralConfigs L (referenceUV_bareOutputSite s j)).indicator Q := rfl
  rw [he]
  exact centralDensity_regular L (referenceUV_bareOutputSite s j) Q hQ

private theorem planeSelectedDensity_width_tendsto
    {r q f : ℕ} (t : NativeUVC3TopDilation) {ι : Type*} {F : Filter ι}
    (w : ι → ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : Tendsto w F (𝓝 w₀))
    (h M : ℕ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    Tendsto (fun i => nativeUVC3TopPlaneSelectedDensity t (w i) h M χ s j x) F
      (𝓝 (nativeUVC3TopPlaneSelectedDensity t w₀ h M χ s j x)) := by
  unfold nativeUVC3TopPlaneSelectedDensity
  apply Tendsto.mul_const
  unfold referencePlanar_barePotential
  refine tendsto_finsetProd _ fun i _ => ?_
  have H : Tendsto (fun z => referencePlanar_widthPotential z _) (𝓝 w₀)
      (𝓝 (referencePlanar_widthPotential w₀
        (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))) :=
    widthPotential_continuousAt hw₀ _
  exact H.comp hw

/-- The compact interval has one side threshold for the L¹ error of
the signed lifted density relative to the planar density at the same
width. The planar density is integrable on the full pinned chart. -/
theorem nativeUVC3TopLiftedSelectedDensity_L1_on_interval
    {r q f : ℕ} [Nonempty (Fin (r+q))] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    let ν := referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)
    (∀ w ∈ Icc a b, Integrable (nativeUVC3TopPlaneSelectedDensity t w h M χ s j) ν) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
      ∀ w ∈ Icc a b, (∫⁻ x, ‖nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j x -
        nativeUVC3TopPlaneSelectedDensity t w h M χ s j x‖ₑ ∂ν) < η := by
  intro ν
  let P := fun w => nativeUVC3TopPlaneSelectedDensity t w h M χ s j
  let side (k : ℕ) : {L : ℝ // 1 ≤ L} :=
    ⟨max (max 1 b) (referencePlanar_side k), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hside : Tendsto side atTop atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop R.val] with k hk
    exact hk.trans (le_max_right _ _)
  have hbase (k : ℕ) : max 1 b ≤ (side k).val := le_max_left _ _
  obtain ⟨⟨K,hK,hbound⟩, htail⟩ :=
    nativeUVC3TopLiftedSelectedDensity_realPeriod_bounds ha hab t h M hh χ s j
  let W (w : ℝ) (L : {L : ℝ // 1 ≤ L}) :=
    nativeUVC3TopLiftedSelectedDensity t w L (zero_lt_one.trans_le L.property) h M χ s j
  have hW (w : ℝ) (hw : w ∈ Icc a b) (L : {L : ℝ // 1 ≤ L}) (hL : max 1 b ≤ L.val) :
      Measurable (W w L) ∧ Integrable (W w L) ν :=
    liftedSelectedDensity_regular t w L (ha.trans_le hw.1) (zero_lt_one.trans_le L.property)
      (hw.2.trans ((le_max_right _ _).trans hL)) h M χ s j
  have hlim (w : ℝ) (hw : w ∈ Icc a b) (x : ReferenceUVBarePositions r q) :
      Tendsto (fun k => W w (side k) x) atTop (𝓝 (P w x)) :=
    nativeUVC3TopLiftedSelectedDensity_tendsto ha hab (ha.trans_le hw.1) side (fun _ => w)
      hside tendsto_const_nhds (Eventually.of_forall fun _ => hw) t h M hh χ s j x
  have hP (w : ℝ) (hw : w ∈ Icc a b) : Measurable (P w) :=
    measurable_of_tendsto_metrizable (fun k => (hW w hw (side k) (hbase k)).1)
      (tendsto_pi_nhds.mpr fun x => hlim w hw x)
  have hPbound (w : ℝ) (hw : w ∈ Icc a b) (x : ReferenceUVBarePositions r q) : ‖P w x‖ₑ ≤ K :=
    le_of_tendsto ((continuous_enorm.tendsto _).comp (hlim w hw x))
      (Eventually.of_forall fun k => hbound w hw.1 hw.2 (side k) (hbase k) (zero_lt_one.trans_le (side k).property) x)
  have hPtail : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℕ, ∀ w ∈ Icc a b,
      (∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖P w x‖ₑ ∂ν) ≤ η := by
    intro η hη
    obtain ⟨R,hR⟩ := htail η hη
    refine ⟨R,fun w hw => ?_⟩
    calc
      _ = ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
          liminf (fun k => ‖W w (side k) x‖ₑ) atTop ∂ν := by
        exact lintegral_congr fun x => ((continuous_enorm.tendsto _).comp (hlim w hw x)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖W w (side k) x‖ₑ ∂ν) atTop :=
        lintegral_liminf_le' fun k => (hW w hw (side k) (hbase k)).2.aestronglyMeasurable.enorm.restrict
      _ ≤ η := liminf_le_of_frequently_le' (Eventually.of_forall
        (fun k => hR w hw.1 hw.2 (side k) (hbase k) (zero_lt_one.trans_le (side k).property))).frequently
  constructor
  · intro w hw
    refine ⟨(hP w hw).aestronglyMeasurable, ?_⟩
    obtain ⟨R,hR⟩ := hPtail 1 zero_lt_one
    unfold HasFiniteIntegral
    rw [← lintegral_add_compl _ (referencePlanar_boxConfigs_measurableSet R)]
    apply ENNReal.add_lt_top.mpr
    refine ⟨lt_of_le_of_lt (lintegral_mono fun x => hPbound w hw x) ?_,
      (hR w hw).trans_lt (by norm_num)⟩
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (ENNReal.mul_ne_top hK (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _ R)).lt_top
  · intro η hη
    by_contra! H
    choose L hL hside' w hw he using fun k : ℕ => H (side k).val
    let ℓ (k : ℕ) : {L : ℝ // 1 ≤ L} := ⟨L k, (side k).property.trans (hside' k)⟩
    have hℓ : Tendsto ℓ atTop atTop := by
      refine tendsto_atTop.mpr fun R => ?_
      filter_upwards [hside.eventually_ge_atTop R] with k hk
      exact hk.trans (hside' k)
    obtain ⟨w₀,hw₀,p,hp,hpLim⟩ := isCompact_Icc.tendsto_subseq hw
    have hlarge (k : ℕ) : max 1 b ≤ L k := (hbase k).trans (hside' k)
    let F := fun k => W (w (p k)) (ℓ (p k))
    let G := fun k => P (w (p k))
    have hmeas (k) : AEStronglyMeasurable (F k) ν :=
      (hW (w (p k)) (hw (p k)) (ℓ (p k)) (hlarge (p k))).2.aestronglyMeasurable
    have hpos : 0 < w₀ := ha.trans_le hw₀.1
    have h1 : Tendsto (fun k => ∫⁻ x, ‖F k x-P w₀ x‖ₑ ∂ν) atTop (𝓝 0) := by
      refine referencePlanar_tendsto_lintegral_sub_of_tails ν F (P w₀) hmeas
        (hP w₀ hw₀).aestronglyMeasurable referencePlanar_boxConfigs
        referencePlanar_boxConfigs_measurableSet (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _)
        (ae_of_all _ fun x => nativeUVC3TopLiftedSelectedDensity_tendsto ha hab hpos (ℓ ∘ p) (w ∘ p)
          (hℓ.comp hp.tendsto_atTop) hpLim (Eventually.of_forall fun _ => hw _)
          t h M hh χ s j x) ?_ ?_
      · exact fun _ => ⟨K,hK,Eventually.of_forall fun k x _ =>
          hbound (w (p k)) (hw (p k)).1 (hw (p k)).2 (L (p k)) (hlarge (p k)) (hL (p k)) x⟩
      · intro δ hδ
        obtain ⟨R,hR⟩ := htail δ hδ
        exact ⟨R,Eventually.of_forall fun k =>
          hR (w (p k)) (hw (p k)).1 (hw (p k)).2 (L (p k)) (hlarge (p k)) (hL (p k))⟩
    have h2 : Tendsto (fun k => ∫⁻ x, ‖G k x-P w₀ x‖ₑ ∂ν) atTop (𝓝 0) := by
      refine referencePlanar_tendsto_lintegral_sub_of_tails ν G (P w₀)
        (fun k => (hP _ (hw _)).aestronglyMeasurable) (hP w₀ hw₀).aestronglyMeasurable
        referencePlanar_boxConfigs referencePlanar_boxConfigs_measurableSet
        (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _)
        (ae_of_all _ fun x => planeSelectedDensity_width_tendsto t (w ∘ p) hpos hpLim h M χ s j x)
        ?_ ?_
      · exact fun _ => ⟨K,hK,Eventually.of_forall fun k x _ => hPbound _ (hw _) x⟩
      · intro δ hδ
        obtain ⟨R,hR⟩ := hPtail δ hδ
        exact ⟨R,Eventually.of_forall fun k => hR _ (hw _)⟩
    have hsum := h1.add h2
    rw [zero_add] at hsum
    obtain ⟨k,hk⟩ := (hsum.eventually (gt_mem_nhds hη)).exists
    apply not_lt_of_ge (he (p k))
    refine lt_of_le_of_lt ?_ hk
    let E (x : ReferenceUVBarePositions r q) := ‖F k x - P w₀ x‖ₑ
    let E' (x : ReferenceUVBarePositions r q) := ‖G k x - P w₀ x‖ₑ
    have hE : AEMeasurable E ν :=
      ((hmeas k).sub (hP w₀ hw₀).aestronglyMeasurable).enorm
    change _ ≤ (∫⁻ x, E x ∂ν) + ∫⁻ x, E' x ∂ν
    rw [← lintegral_add_left' hE E']
    refine lintegral_mono fun x => ?_
    change ‖F k x-G k x‖ₑ ≤ _
    have Hx := enorm_sub_le (a := F k x-P w₀ x) (b := G k x-P w₀ x)
    rwa [sub_sub_sub_cancel_right] at Hx

end TiltedIsing.Impl.Reference
