-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinEnumeration
public import Mathlib.MeasureTheory.Measure.Map
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionMarkLaw

/-! # From individual patterns to the complete perturbed group tail -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section

/-- Given the history, the probability of all specified marks is bounded by
the product of their positive activities (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The equality
before taking the bound uses independence of the actual mark coordinates. -/
theorem interfacePerturbedSpecifiedMarks_le {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (β : ℝ) (w : Option F.Sector) (I : Finset (F.Plaquette w)) (J : Finset (F.Label w)) :
    interfacePerturbedAllLabelMarks F β w I {m | ∀ x ∈ J, m x = true} ≤
      ∏ x ∈ J, ENNReal.ofReal (interfacePositiveMarkWeight F β w x) := by
  have h := (interfacePerturbedAllLabelMarks_independent F β w I).measure_inter_preimage_eq_mul
    J (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton _)
  have he : {m : F.Label w → Bool | ∀ x ∈ J, m x = true} =
      ⋂ x ∈ J, (fun m : F.Label w → Bool => m x) ⁻¹' {true} := by
    ext m
    simp
  rw [he, h]
  apply Finset.prod_le_prod
  intro x _
  exact (interfacePerturbedAllLabelMarks_coordinate F β w I x).le.trans
    (ENNReal.ofReal_le_ofReal (interfacePerturbedMarkProbability_le_weight F β w I x))

/-- A specified group event and its specified mark event can be summed jointly,
using a uniform conditional mark bound. Each independent copy may have a
different law, retained label list, and group set. -/
theorem interfacePerturbedSpecifiedPairs_le_of_conditional_marks
    {H₁ H₂ : Type*} (p₁ : H₁ → ENNReal) (p₂ : H₂ → ENNReal)
    (mark₁ : H₁ → ENNReal) (mark₂ : H₂ → ENNReal)
    (group₁ group₂ marks₁ marks₂ : ENNReal)
    (hgroup₁ : (∑' h, p₁ h) ≤ group₁) (hgroup₂ : (∑' h, p₂ h) ≤ group₂)
    (hmark₁ : ∀ h, mark₁ h ≤ marks₁) (hmark₂ : ∀ h, mark₂ h ≤ marks₂) :
    (∑' h₁, ∑' h₂, (p₁ h₁ * mark₁ h₁) * (p₂ h₂ * mark₂ h₂)) ≤
      group₁ * group₂ * (marks₁ * marks₂) := by
  have h₁ : (∑' h, p₁ h * mark₁ h) ≤ group₁ * marks₁ := by
    refine (ENNReal.tsum_le_tsum fun h => mul_le_mul' le_rfl (hmark₁ h)).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' hgroup₁ le_rfl
  have h₂ : (∑' h, p₂ h * mark₂ h) ≤ group₂ * marks₂ := by
    refine (ENNReal.tsum_le_tsum fun h => mul_le_mul' le_rfl (hmark₂ h)).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' hgroup₂ le_rfl
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul' h₁ h₂).trans_eq (by ac_rfl)

/-- Sum all complete histories over the same fixed thin pattern before counting
patterns. The event and activity are indexed by the whole group states. -/
theorem interfacePerturbedPatternEvent_le_of_specifiedGroups
    {Ω Group : Type*} [MeasurableSpace Ω] [Countable Group] (μ : Measure Ω)
    (occurs : Group → Set Ω) (activity : Group → ENNReal) (event : Set Ω)
    (hcover : event ⊆ ⋃ g, occurs g)
    (hoccurs : ∀ g, μ (occurs g) ≤ activity g) :
    μ event ≤ ∑' g, activity g :=
  (measure_mono hcover).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hoccurs))

/-- Union bound over all rooted thin quotient patterns of the specified sizes. Every pattern event includes all its internal histories.
The rooted count is on the quotient itself. -/
theorem interfacePerturbedThinEvent_le_of_patternBound
    {L : AddSubgroup HexCoord} [Finite (QuotientHexVertex L)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : QuotientHexVertex L) (s : ℕ) (a : ℝ)
    (ha : 2 * max (Real.log 729) (Real.log 2) ≤ a)
    (patterns : Finset (Finset (Sym2 (QuotientHexVertex L))))
    (present : Finset (Sym2 (QuotientHexVertex L)) → Set Ω) (thinEvent : Set Ω)
    (hroot : ∀ P ∈ patterns, P ∈ TorusPatterns.rootedLozengePatterns x P.card)
    (hsize : ∀ P ∈ patterns, s ≤ P.card)
    (hcover : thinEvent ⊆ ⋃ P ∈ (patterns : Set _), present P)
    (hP : ∀ P ∈ patterns, μ (present P) ≤ ENNReal.ofReal (Real.exp (-a * P.card))) :
    μ thinEvent ≤ ENNReal.ofReal (2 * Real.exp (-(a / 2) * s)) := by
  calc
    _ ≤ ∑ P ∈ patterns, μ (present P) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ P ∈ patterns, ENNReal.ofReal (Real.exp (-a * P.card)) :=
      Finset.sum_le_sum hP
    _ = ENNReal.ofReal (∑ P ∈ patterns, Real.exp (-a * P.card)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (interfacePerturbedThinEnumeration_le_of_patternMass x s a ha patterns
        (fun P => Real.exp (-a * P.card)) hroot hsize (fun _ _ => le_rfl))

/-- A visible fat group forces a reference witness and is bounded by the witness
probability in the image law. The inclusion is separate from the marginal identity:
there is no estimate on the conditional weight of one fat group. -/
theorem interfacePerturbedFatEvent_le_of_witnessTail
    {Ω Image : Type*} [MeasurableSpace Ω] [MeasurableSpace Image]
    (μ : Measure Ω) (ν : Measure Image) (image : Ω → Image) (himage : Measurable image)
    (hmarginal : μ.map image = ν) (fatEvent : Set Ω) (witness : Set Image)
    (hwitness : MeasurableSet witness)
    (hfat : fatEvent ⊆ image ⁻¹' witness) (C c B : ℝ) (s : ℕ)
    (htail : ν witness ≤ ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) B))) :
    μ fatEvent ≤ ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) B)) := by
  apply (measure_mono hfat).trans
  rw [← Measure.map_apply himage hwitness, hmarginal]
  exact htail

/-- Complete primitive tail from the thin rooted sum and the fat witness event. The two event estimates need not use the same constants. -/
theorem interfacePerturbedPrimitiveTail_le_of_thin_and_fat
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (primitive thin fat : Set Ω) (hcover : primitive ⊆ thin ∪ fat)
    (A C c B : ℝ) (s : ℕ) (hC : 0 ≤ C)
    (hthin : μ thin ≤ ENNReal.ofReal (2 * Real.exp (-(A / 2) * s)))
    (hfat : μ fat ≤ ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) B))) :
    μ primitive ≤ ENNReal.ofReal
      (2 * Real.exp (-(A / 2) * s) + C * Real.exp (-c * max (s : ℝ) B)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hthin hfat))

end
end TiltedIsing.Impl.Interface
