-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Weighted variation for pinned histories with moving retained positions -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem pinnedHistoryPushforward_map_difference
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hDi : Integrable D (μ.variation.prod m))
    {k k₀ : X × Y → Z} (hk : Measurable k) (hk₀ : Measurable k₀)
    {S : Set (X × Y)} (hS : MeasurableSet S) (heq : EqOn k k₀ S) :
    pinnedHistoryPushforward μ m D k - pinnedHistoryPushforward μ m D k₀ =
      pinnedHistoryPushforward μ m (Sᶜ.indicator D) k -
        pinnedHistoryPushforward μ m (Sᶜ.indicator D) k₀ := by
  classical
  let a (p : X × Y) := ComplexMeasure.rnDeriv μ μ.variation p.1
  let F (p : X × Y) := D p * a p
  have hFi : Integrable F (μ.variation.prod m) :=
    hDi.mul_bdd ((measurable_complexRnDeriv μ).comp measurable_fst).aestronglyMeasurable
      (ae_norm_rnDeriv_prod_le_one μ m)
  have hInd (A : Set (X × Y)) :
      (fun p => A.indicator D p * a p) = A.indicator F := by
    funext p
    by_cases hp : p ∈ A <;> simp [hp, F]
  change ((μ.variation.prod m).withDensityᵥ F).map k -
      ((μ.variation.prod m).withDensityᵥ F).map k₀ =
    ((μ.variation.prod m).withDensityᵥ _).map k -
      ((μ.variation.prod m).withDensityᵥ _).map k₀
  rw [hInd]
  have hsplit : (μ.variation.prod m).withDensityᵥ F =
      (μ.variation.prod m).withDensityᵥ (S.indicator F) +
      (μ.variation.prod m).withDensityᵥ (Sᶜ.indicator F) := by
    rw [← withDensityᵥ_add (hFi.indicator hS) (hFi.indicator hS.compl)]
    congr 1
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  have hmap :
      ((μ.variation.prod m).withDensityᵥ (S.indicator F)).map k =
        ((μ.variation.prod m).withDensityᵥ (S.indicator F)).map k₀ := by
    ext A hA : 1
    rw [VectorMeasure.map_apply _ hk hA, VectorMeasure.map_apply _ hk₀ hA,
      withDensityᵥ_apply (hFi.indicator hS) (hk hA),
      withDensityᵥ_apply (hFi.indicator hS) (hk₀ hA),
      ← integral_indicator (hk hA), ← integral_indicator (hk₀ hA)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (k ⁻¹' A).indicator (S.indicator F) p =
        (k₀ ⁻¹' A).indicator (S.indicator F) p
      simp only [indicator_apply, mem_preimage]
      by_cases hp : p ∈ S
      · rw [heq hp]
      · simp [hp]
  rw [hsplit, VectorMeasure.map_add, VectorMeasure.map_add]
  rw [hmap, add_sub_add_left_eq_sub]

/-- Changing the retained positions charges only the part of the history
where the maps differ. The density change is charged using the torus map. -/
theorem pinnedHistoryPushforward_weightedVariation_le
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    {D E : X × Y → ℂ} (hD : Measurable D) (hE : Measurable E)
    (hDi : Integrable D (μ.variation.prod m)) (hEi : Integrable E (μ.variation.prod m))
    {k k₀ : X × Y → Z} (hk : Measurable k) (hk₀ : Measurable k₀)
    (W : Z → ℝ≥0∞) (hW : Measurable W) :
    let S := {p | k p ≠ k₀ p}
    (∫⁻ z, W z ∂(pinnedHistoryPushforward μ m D k -
        pinnedHistoryPushforward μ m E k₀).variation) ≤
      (∫⁻ p, ‖D p - E p‖ₑ * W (k p) ∂μ.variation.prod m) +
      (∫⁻ p, ‖S.indicator E p‖ₑ * W (k p) ∂μ.variation.prod m) +
      (∫⁻ p, ‖S.indicator E p‖ₑ * W (k₀ p) ∂μ.variation.prod m) := by
  let A := pinnedHistoryPushforward μ m D k
  let B := pinnedHistoryPushforward μ m E k
  let C := pinnedHistoryPushforward μ m E k₀
  let S := {p | k p = k₀ p}
  have hS : MeasurableSet S := measurableSet_eq_fun hk hk₀
  let E' := Sᶜ.indicator E
  let B' := pinnedHistoryPushforward μ m E' k
  let C' := pinnedHistoryPushforward μ m E' k₀
  have hBC : B - C = B' - C' :=
    pinnedHistoryPushforward_map_difference μ m E hEi hk hk₀ hS fun _ h => h
  have hvar : (A - C).variation ≤ (A - B).variation + B'.variation + C'.variation := by
    calc
      _ = ((A - B) + (B - C)).variation := by rw [sub_add_sub_cancel]
      _ ≤ (A - B).variation + (B - C).variation := VectorMeasure.variation_add_le
      _ ≤ _ := by
        rw [hBC, add_assoc]
        exact add_le_add le_rfl (VectorMeasure.variation_sub_le (μ := B') (ν := C'))
  intro S'
  refine (lintegral_mono' hvar le_rfl).trans ?_
  simp only [lintegral_add_measure]
  exact add_le_add
    (add_le_add (pinnedHistoryPushforward_sub_variation_le μ m D E hD hE hDi hEi k hk W hW)
      ((pinnedHistoryPushforward_spec μ m E' (hE.indicator hS.compl)
        (hEi.indicator hS.compl) k hk).2.1 W hW))
    ((pinnedHistoryPushforward_spec μ m E' (hE.indicator hS.compl)
      (hEi.indicator hS.compl) k₀ hk₀).2.1 W hW)

/-- Restricting the translation domain is equivalent to setting the signed
density to zero outside that domain. -/
theorem pinnedHistoryPushforward_restrict_eq_indicator
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    {S : Set Y} (hS : MeasurableSet S) (D : X × Y → ℂ)
    (hDi : Integrable D (μ.variation.prod (m.restrict S))) (k : X × Y → Z) :
    pinnedHistoryPushforward μ (m.restrict S) D k =
      pinnedHistoryPushforward μ m ((Set.univ ×ˢ S).indicator D) k := by
  classical
  let Q : Set (X × Y) := Set.univ ×ˢ S
  have hQ : MeasurableSet Q := MeasurableSet.univ.prod hS
  have hRes : μ.variation.prod (m.restrict S) = (μ.variation.prod m).restrict Q := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  let a (p : X × Y) := ComplexMeasure.rnDeriv μ μ.variation p.1
  have ha : Measurable a := (measurable_complexRnDeriv μ).comp measurable_fst
  have hI : Integrable (fun p => D p * a p) (μ.variation.prod (m.restrict S)) :=
    hDi.mul_bdd ha.aestronglyMeasurable (ae_norm_rnDeriv_prod_le_one μ _)
  have hI' : Integrable (Q.indicator (fun p => D p * a p)) (μ.variation.prod m) :=
    (integrable_indicator_iff hQ).2 (by simpa only [IntegrableOn, ← hRes] using hI)
  have hEq : (fun p => Q.indicator D p * a p) = Q.indicator (fun p => D p * a p) := by
    funext p
    by_cases hp : p ∈ Q <;> simp [hp]
  unfold pinnedHistoryPushforward
  change ((μ.variation.prod (m.restrict S)).withDensityᵥ _).map k =
    ((μ.variation.prod m).withDensityᵥ (fun p => Q.indicator D p * a p)).map k
  rw [hEq]
  congr 1
  ext B hB : 1
  rw [withDensityᵥ_apply hI hB, withDensityᵥ_apply hI' hB, hRes,
    Measure.restrict_restrict hB, integral_indicator hQ, Measure.restrict_restrict hQ, inter_comm]

/-- The placement comparison in weighted variation. The common bound on
the two pulled-back weights allows a quotient weight at each period and a
fixed planar envelope. -/
theorem pinnedHistoryPushforward_weightedVariation_tendsto_of_domination
    {ι X Y Z : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : ι → X × Y → ℂ) (E : X × Y → ℂ)
    (k : ι → X × Y → Z) (k₀ : X × Y → Z)
    (W : ι → Z → ℝ≥0∞) (V : X × Y → ℝ≥0∞)
    (hE : Measurable E) (hEi : Integrable E (μ.variation.prod m))
    (hk₀ : Measurable k₀)
    (hMeas : ∀ᶠ L in l, Measurable (D L) ∧ Integrable (D L) (μ.variation.prod m) ∧
      Measurable (k L) ∧ Measurable (W L))
    (hV : ∀ p, V p < ⊤)
    (hWeight : ∀ᶠ L in l, ∀ p, W L (k L p) ≤ V p ∧ W L (k₀ p) ≤ V p)
    (G : X × Y → ℝ≥0∞) (hG : (∫⁻ p, G p ∂μ.variation.prod m) < ⊤)
    (hDom : ∀ᶠ L in l, ∀ᵐ p ∂μ.variation.prod m,
      ‖D L p - E p‖ₑ * V p ≤ G p ∧ ‖E p‖ₑ * V p ≤ G p)
    (hLim : ∀ᵐ p ∂μ.variation.prod m,
      Tendsto (fun L => D L p) l (𝓝 (E p)) ∧ ∀ᶠ L in l, k L p = k₀ p) :
    Tendsto (fun L => ∫⁻ z, W L z ∂(pinnedHistoryPushforward μ m (D L) (k L) -
        pinnedHistoryPushforward μ m E k₀).variation) l (𝓝 0) := by
  let S (L : ι) := {p | k L p ≠ k₀ p}
  let M := μ.variation.prod m
  have hDensity : Tendsto (fun L => ∫⁻ p, ‖D L p - E p‖ₑ * W L (k L p) ∂M) l (𝓝 0) := by
    rw [← lintegral_zero (μ := M)]
    refine tendsto_lintegral_filter_of_dominated_convergence G ?_ ?_ hG.ne ?_
    · filter_upwards [hMeas] with L ⟨hD, _, hk, hW⟩
      exact ((hD.sub hE).enorm.mul (hW.comp hk))
    · filter_upwards [hWeight, hDom] with L hW hB
      filter_upwards [hB] with p hp
      exact (mul_le_mul' le_rfl (hW p).1).trans hp.1
    · filter_upwards [hLim] with p hp
      have hNorm : Tendsto (fun L => ‖D L p - E p‖ₑ) l (𝓝 0) := by
        simpa using (hp.1.sub_const (E p)).enorm
      have hUpper : Tendsto (fun L => ‖D L p - E p‖ₑ * V p) l (𝓝 0) := by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := V p) hNorm (Or.inr (hV p).ne)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Eventually.of_forall fun _ => zero_le)
        (hWeight.mono fun L hW => mul_le_mul' le_rfl (hW p).1)
  have hTail (c : ι → X × Y → Z) (hc : ∀ᶠ L in l, Measurable (c L))
      (hcV : ∀ᶠ L in l, ∀ p, W L (c L p) ≤ V p) :
      Tendsto (fun L => ∫⁻ p, ‖(S L).indicator E p‖ₑ * W L (c L p) ∂M) l (𝓝 0) := by
    rw [← lintegral_zero (μ := M)]
    refine tendsto_lintegral_filter_of_dominated_convergence G ?_ ?_ hG.ne ?_
    · filter_upwards [hMeas, hc] with L ⟨_, _, hk, hW⟩ hc
      exact ((hE.indicator (measurableSet_eq_fun hk hk₀).compl).enorm.mul (hW.comp hc))
    · filter_upwards [hcV, hDom] with L hW hB
      filter_upwards [hB] with p hp
      by_cases hs : p ∈ S L
      · simpa only [indicator_of_mem hs] using (mul_le_mul' le_rfl (hW p)).trans hp.2
      · simp [hs]
    · filter_upwards [hLim] with p hp
      refine tendsto_const_nhds.congr' (hp.2.mono fun L he => ?_)
      have hs : p ∉ S L := not_not_intro he
      simp [hs]
  have hTail₁ := hTail k (hMeas.mono fun _ h => h.2.2.1)
    (hWeight.mono fun _ h p => (h p).1)
  have hTail₂ := hTail (fun _ => k₀) (Eventually.of_forall fun _ => hk₀)
    (hWeight.mono fun _ h p => (h p).2)
  have hSum := (hDensity.add hTail₁).add hTail₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hSum)
    (Eventually.of_forall fun _ => zero_le) ?_
  exact hMeas.mono fun L ⟨hD, hDi, hk, hW⟩ =>
    pinnedHistoryPushforward_weightedVariation_le μ m hD hE hDi hEi hk hk₀ (W L) hW

end TiltedIsing.Impl.Reference.Packet7R1
