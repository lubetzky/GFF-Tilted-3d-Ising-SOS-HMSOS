-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode
public import TiltedIsing.Impl.Transfer.ProperLiftUnconditional
import Mathlib.Tactic

/-!
# One localization event for a compact-support family

The support localization in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`], depends on
the fixed support set and the matching, not on the particular test inside the support set.
This packages that shared event and its implication for each member of the C¹ test family.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- Continuity from below turns almost-sure eventual membership in a monotone family into
probabilities tending to one. This form does not require separate measurability of the family
members: `MeasureTheory.tendsto_measure_iUnion_atTop` applies to arbitrary sets. -/
theorem probability_tendsto_one_of_ae_eventually_monotone
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : ℝ → Set α) (hmono : Monotone A)
    (hAE : ∀ᵐ x ∂μ, ∃ r₀ : ℝ, ∀ r ≥ r₀, x ∈ A r) :
    Filter.Tendsto (fun r => μ (A r)) atTop (𝓝 1) := by
  let U : Set α := ⋃ r : ℝ, A r
  have hUae : ∀ᵐ x ∂μ, x ∈ U := hAE.mono fun x hx => by
    obtain ⟨r₀, hr₀⟩ := hx
    exact Set.mem_iUnion.mpr ⟨max r₀ 0, hr₀ _ (le_max_left _ _)⟩
  have hsubset : (Set.univ : Set α) ≤ᵐ[μ] U := hUae.mono fun _ hx _ => hx
  have hunion : μ U = 1 := by
    have hge : 1 ≤ μ U := by
      simpa using (measure_mono_ae hsubset)
    have hle : μ U ≤ 1 := by
      calc
        μ U ≤ μ Set.univ := measure_mono (Set.subset_univ U)
        _ = 1 := measure_univ
    exact le_antisymm hle hge
  have hcont := tendsto_measure_iUnion_atTop (μ := μ) hmono
  simpa [Function.comp_def, U, hunion] using hcont

/-- Continuity from below for an increasing family that eventually contains almost every point,
with the limit written as the total mass of the underlying finite measure. -/
theorem measure_tendsto_mass_of_ae_eventually_monotone
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : ℝ → Set α) (hmono : Monotone A)
    (hAE : ∀ᵐ x ∂μ, ∃ r₀ : ℝ, ∀ r ≥ r₀, x ∈ A r) :
    Filter.Tendsto (fun r => μ (A r)) atTop (𝓝 (μ Set.univ)) := by
  let U : Set α := ⋃ r : ℝ, A r
  have hUae : ∀ᵐ x ∂μ, x ∈ U := hAE.mono fun x hx => by
    obtain ⟨r₀, hr₀⟩ := hx
    exact Set.mem_iUnion.mpr ⟨max r₀ 0, hr₀ _ (le_max_left _ _)⟩
  have hUeq : μ U = μ Set.univ := by
    have hset : U =ᵐ[μ] Set.univ := by
      filter_upwards [hUae] with x hx
      simp [hx]
    exact measure_congr hset
  have hcont := tendsto_measure_iUnion_atTop (μ := μ) hmono
  simpa [Function.comp_def, U, hUeq] using hcont

/-- The localization event common to every test function supported in `K`. Outside the stated
diagonal ball, the entire physical interpolation segment and its linear endpoint miss `K`
(§6.1 [`sec:quantitative-coordinate-change`]). -/
def coordinateChangeSharedLocalizationEvent
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (K : Set DiagonalPoint) (k R : ℝ) : Prop :=
  ∀ t : DiagonalPoint,
    t ∉ Metric.closedBall (0 : DiagonalPoint) R →
      (∀ r ∈ Set.uIcc (0 : ℝ) (coordinateChangeCenteredHeight L M t),
        coordinateChangeRescale k
          (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r) ∉ K) ∧
      coordinateChangeRescale k
        (coordinateChangeLinearBase (coordinateChangeAlpha L) t) ∉ K

private theorem coordinateChangeLinearBase_radius_lower
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    (lozengeOrientationDensity L 2) * diagonalRadius t ≤
      diagonalRadius (coordinateChangeLinearBase (coordinateChangeAlpha L) t) := by
  let α := coordinateChangeAlpha L
  let ρ₃ := lozengeOrientationDensity L 2
  have hsum := lozengeOrientationDensity_sum L
  have hρ₃ : 0 ≤ ρ₃ := (L.density_positive 2).le
  have hα₁ : 0 ≤ α.1 := (L.density_positive 0).le
  have hα₂ : 0 ≤ α.2 := (L.density_positive 1).le
  have hα₂one : α.2 ≤ 1 := by
    dsimp [α, coordinateChangeAlpha]
    rw [← hsum]
    dsimp [lozengeOrientationDensity]
    nlinarith [L.density_positive 0, L.density_positive 2]
  have hα₁one : α.1 ≤ 1 := by
    dsimp [α, coordinateChangeAlpha]
    rw [← hsum]
    dsimp [lozengeOrientationDensity]
    nlinarith [L.density_positive 1, L.density_positive 2]
  have hρ : ρ₃ = 1 - α.1 - α.2 := by
    dsimp [ρ₃, α, coordinateChangeAlpha]
    rw [← hsum]
    ring
  have hcoord₁ : ρ₃ * t.1 =
      (1 - α.2) * (coordinateChangeLinearBase α t).1 +
        α.2 * (coordinateChangeLinearBase α t).2 := by
    rw [hρ]
    dsimp [coordinateChangeLinearBase]
    ring
  have hcoord₂ : ρ₃ * t.2 =
      α.1 * (coordinateChangeLinearBase α t).1 +
        (1 - α.1) * (coordinateChangeLinearBase α t).2 := by
    rw [hρ]
    dsimp [coordinateChangeLinearBase]
    ring
  have hA : 0 ≤ 1 - α.2 := by linarith
  have hB : 0 ≤ 1 - α.1 := by linarith
  have hbound₁ : ρ₃ * |t.1| ≤ diagonalRadius (coordinateChangeLinearBase α t) := by
    calc
      ρ₃ * |t.1| = |ρ₃ * t.1| := by rw [abs_mul, abs_of_nonneg hρ₃]
      _ ≤ (1 - α.2) * |(coordinateChangeLinearBase α t).1| +
          α.2 * |(coordinateChangeLinearBase α t).2| := by
        rw [hcoord₁]
        calc
          _ ≤ |(1 - α.2) * (coordinateChangeLinearBase α t).1| +
              |α.2 * (coordinateChangeLinearBase α t).2| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hα₂]
      _ ≤ diagonalRadius (coordinateChangeLinearBase α t) := by
        have hmax₁ := le_max_left |(coordinateChangeLinearBase α t).1|
          |(coordinateChangeLinearBase α t).2|
        have hmax₂ := le_max_right |(coordinateChangeLinearBase α t).1|
          |(coordinateChangeLinearBase α t).2|
        dsimp [diagonalRadius]
        nlinarith [mul_le_mul_of_nonneg_left hmax₁ hA,
          mul_le_mul_of_nonneg_left hmax₂ hα₂]
  have hbound₂ : ρ₃ * |t.2| ≤ diagonalRadius (coordinateChangeLinearBase α t) := by
    calc
      ρ₃ * |t.2| = |ρ₃ * t.2| := by rw [abs_mul, abs_of_nonneg hρ₃]
      _ ≤ α.1 * |(coordinateChangeLinearBase α t).1| +
          (1 - α.1) * |(coordinateChangeLinearBase α t).2| := by
        rw [hcoord₂]
        calc
          _ ≤ |α.1 * (coordinateChangeLinearBase α t).1| +
              |(1 - α.1) * (coordinateChangeLinearBase α t).2| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hα₁, abs_of_nonneg hB]
      _ ≤ diagonalRadius (coordinateChangeLinearBase α t) := by
        have hmax₁ := le_max_left |(coordinateChangeLinearBase α t).1|
          |(coordinateChangeLinearBase α t).2|
        have hmax₂ := le_max_right |(coordinateChangeLinearBase α t).1|
          |(coordinateChangeLinearBase α t).2|
        dsimp [diagonalRadius]
        nlinarith [mul_le_mul_of_nonneg_left hmax₁ hα₁,
          mul_le_mul_of_nonneg_left hmax₂ hB]
  unfold diagonalRadius
  have hm : ρ₃ * max |t.1| |t.2| =
      max (ρ₃ * |t.1|) (ρ₃ * |t.2|) := by
    rcases le_total |t.1| |t.2| with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hρ₃)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hρ₃)]
  rw [hm]
  exact max_le_iff.mpr ⟨hbound₁, hbound₂⟩

private theorem coordinateChangePhysicalBase_radius_lower
    (α t : DiagonalPoint) (r : ℝ) :
    diagonalRadius (coordinateChangeLinearBase α t) - |r| ≤
      diagonalRadius (coordinateChangePhysicalBase α t r) := by
  have h₁ : |(coordinateChangeLinearBase α t).1| - |r| ≤
      |(coordinateChangeLinearBase α t).1 + r| := by
    have h := abs_add_le ((coordinateChangeLinearBase α t).1 + r) (-r)
    have h' : |(coordinateChangeLinearBase α t).1| ≤
        |(coordinateChangeLinearBase α t).1 + r| + |r| := by
      simpa [sub_eq_add_neg, add_assoc] using h
    linarith
  have h₂ : |(coordinateChangeLinearBase α t).2| - |r| ≤
      |(coordinateChangeLinearBase α t).2 + r| := by
    have h := abs_add_le ((coordinateChangeLinearBase α t).2 + r) (-r)
    have h' : |(coordinateChangeLinearBase α t).2| ≤
        |(coordinateChangeLinearBase α t).2 + r| + |r| := by
      simpa [sub_eq_add_neg, add_assoc] using h
    linarith
  dsimp [diagonalRadius, coordinateChangePhysicalBase]
  rcases le_total |(coordinateChangeLinearBase α t).1|
      |(coordinateChangeLinearBase α t).2| with h | h
  · rw [max_eq_right h]
    exact h₂.trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact h₁.trans (le_max_left _ _)

private theorem coordinateChangeRescale_misses_of_radius
    (K : Set DiagonalPoint) (S k : ℝ) (hK : ∀ x ∈ K, diagonalRadius x ≤ S)
    (hk : 0 < k) (y : DiagonalPoint) (hlarge : S * k < diagonalRadius y) :
    coordinateChangeRescale k y ∉ K := by
  intro hyK
  have hy := hK _ hyK
  have hy₁ := (max_le_iff.mp hy).1
  have hy₂ := (max_le_iff.mp hy).2
  change |y.1 / k| ≤ S at hy₁
  change |y.2 / k| ≤ S at hy₂
  rw [abs_div, abs_of_pos hk] at hy₁ hy₂
  have hy₁' : |y.1| ≤ S * k := (div_le_iff₀ hk).mp hy₁
  have hy₂' : |y.2| ≤ S * k := (div_le_iff₀ hk).mp hy₂
  have : diagonalRadius y ≤ S * k := max_le_iff.mpr ⟨hy₁', hy₂'⟩
  exact (not_lt_of_ge this) hlarge

/-- Uniform compact-support localization from the pathwise sublinear remainder. `Cloc` only
needs to dominate the compact support radius after the inverse-chart lower bound. -/
theorem coordinateChangeSharedLocalizationEvent_eventually_of_sublinear
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (S Cloc : ℝ)
    (hS : 0 ≤ S) (hK : ∀ x ∈ K, diagonalRadius x ≤ S) (hCloc : 0 ≤ Cloc)
    (hlargeCloc : S < (lozengeOrientationDensity L 2 / 2) * Cloc)
    (M : PlaneHoneycombMatching)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M)
      (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1)) :
    ∃ k₀ : ℝ, ∀ k ≥ k₀,
      coordinateChangeSharedLocalizationEvent L M K k (Cloc * k) := by
  have hρ₃ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hε : 0 < lozengeOrientationDensity L 2 / 2 := by positivity
  obtain ⟨R₀, hR₀, hgrowth⟩ := hsub (lozengeOrientationDensity L 2 / 2) hε
  let k₀ := max 1 (R₀ / Cloc)
  have hClocpos : 0 < Cloc := by nlinarith [hρ₃, hS, hlargeCloc]
  have hk₀ : 0 < k₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨k₀, ?_⟩
  intro k hk
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hkR : R₀ ≤ Cloc * k := by
    have hratio : R₀ / Cloc ≤ k := (le_max_right _ _).trans hk
    rw [div_le_iff₀ hClocpos] at hratio
    nlinarith [hratio]
  have hClocscale : S * k <
      (lozengeOrientationDensity L 2 / 2) * (Cloc * k) := by
    nlinarith [hlargeCloc, hkpos]
  intro t ht
  have hrad : Cloc * k < diagonalRadius t := by
    have hdist : dist t 0 = diagonalRadius t := by
      simp [dist_zero_right, diagonalRadius, Prod.norm_def]
    have ht' : ¬ diagonalRadius t ≤ Cloc * k := by
      intro hrad'
      apply ht
      exact (Metric.mem_closedBall).2 (by rw [hdist]; exact hrad')
    exact lt_of_not_ge ht'
  have hlarge : R₀ ≤ diagonalRadius t := le_trans hkR hrad.le
  have hrem := hgrowth (diagonalRadius t) hlarge t le_rfl
  have hcentered : coordinateChangeCenteredHeight L M t =
      diagonalLiftRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) t := by
    simp [coordinateChangeCenteredHeight, diagonalLiftRemainder,
      coordinateChangeAlpha]
  have hheight : |coordinateChangeCenteredHeight L M t| ≤
      (lozengeOrientationDensity L 2 / 2) * diagonalRadius t := by
    rw [hcentered]
    exact hrem
  have hradnonneg : 0 ≤ diagonalRadius t := by simp [diagonalRadius]
  have hlinear := coordinateChangeLinearBase_radius_lower L t
  have hphysical_lower (r : ℝ)
      (hr : |r| ≤ |coordinateChangeCenteredHeight L M t|) :
      (lozengeOrientationDensity L 2 / 2) * diagonalRadius t ≤
        diagonalRadius (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r) := by
    calc
      (lozengeOrientationDensity L 2 / 2) * diagonalRadius t ≤
          lozengeOrientationDensity L 2 * diagonalRadius t - |r| := by
            nlinarith [hheight, hr, hradnonneg]
      _ ≤ diagonalRadius (coordinateChangeLinearBase (coordinateChangeAlpha L) t) - |r| :=
        sub_le_sub_right hlinear |r|
      _ ≤ diagonalRadius (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r) :=
        coordinateChangePhysicalBase_radius_lower _ _ _
  have hphysical_miss (r : ℝ)
      (hr : |r| ≤ |coordinateChangeCenteredHeight L M t|) :
      coordinateChangeRescale k
          (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r) ∉ K := by
    apply coordinateChangeRescale_misses_of_radius K S k hK hkpos
    calc
      S * k < (lozengeOrientationDensity L 2 / 2) * (Cloc * k) := hClocscale
      _ ≤ (lozengeOrientationDensity L 2 / 2) * diagonalRadius t :=
        mul_le_mul_of_nonneg_left hrad.le (by positivity)
      _ ≤ diagonalRadius
          (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r) := hphysical_lower r hr
  have hlinear_miss : coordinateChangeRescale k
      (coordinateChangeLinearBase (coordinateChangeAlpha L) t) ∉ K := by
    apply coordinateChangeRescale_misses_of_radius K S k hK hkpos
    calc
      S * k < (lozengeOrientationDensity L 2 / 2) * (Cloc * k) := hClocscale
      _ ≤ (lozengeOrientationDensity L 2 / 2) * diagonalRadius t :=
        mul_le_mul_of_nonneg_left hrad.le (by positivity)
      _ ≤ lozengeOrientationDensity L 2 * diagonalRadius t := by
        nlinarith [hradnonneg]
      _ ≤ diagonalRadius (coordinateChangeLinearBase (coordinateChangeAlpha L) t) := hlinear
  constructor
  · intro r hr
    have hrabs : |r| ≤ |coordinateChangeCenteredHeight L M t| := by
      rcases Set.mem_uIcc.mp hr with ⟨hr0, hrg⟩ | ⟨hgr, hr0⟩
      · rw [abs_of_nonneg hr0, abs_of_nonneg (le_trans hr0 hrg)]
        exact hrg
      · rw [abs_of_nonpos hr0, abs_of_nonpos (le_trans hgr hr0)]
        linarith
    exact hphysical_miss r hrabs
  · exact hlinear_miss

/-- The pathwise estimate is isolated in `hlocalize`. Its tail events, rather than the
scale-specific events (which include rescaled coordinates), form the increasing family used for
the a.s.-to-probability step. -/
theorem coordinateChangeSharedLocalizationEvent_probability_tendsto_one
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (hK : IsCompact K) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧
      Filter.Tendsto
        (fun k : ℝ => L.measure {M : PlaneHoneycombMatching |
          coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
        atTop (𝓝 1) := by
  obtain ⟨S₀, hKball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : DiagonalPoint)).mp hK.isBounded
  let S := max S₀ 0
  have hS : 0 ≤ S := le_max_right _ _
  have hKbound : ∀ x ∈ K, diagonalRadius x ≤ S := by
    intro x hx
    have hxball0 := hKball hx
    have hdist0 : dist x 0 ≤ S₀ := Metric.mem_closedBall.mp hxball0
    have hdist : dist x 0 ≤ S := hdist0.trans (le_max_left _ _)
    have hdist_eq : dist x 0 = diagonalRadius x := by
      simp [dist_zero_right, diagonalRadius, Prod.norm_def]
    rw [← hdist_eq]
    exact hdist
  have hρ₃ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let Cloc := (S + 1) * (2 / lozengeOrientationDensity L 2)
  have hCloc : 0 ≤ Cloc := by dsimp [Cloc]; positivity
  have hlargeCloc : S < (lozengeOrientationDensity L 2 / 2) * Cloc := by
    dsimp [Cloc]
    field_simp [ne_of_gt hρ₃]
    nlinarith
  letI : IsProbabilityMeasure L.measure := L.probability
  let A : ℝ → Set PlaneHoneycombMatching := fun s =>
    {M | ∀ k ≥ s, coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)}
  have hmono : Monotone A := by
    intro s₁ s₂ hs M hM k hk
    exact hM k (le_trans hs hk)
  have hAE₀ := positive_density_proper_lift_sublinear_growth_unconditional L
  have hAE : ∀ᵐ M ∂L.measure, ∃ s₀ : ℝ, ∀ s ≥ s₀, M ∈ A s :=
    hAE₀.mono fun M hsub => by
      obtain ⟨k₀, hk₀⟩ := coordinateChangeSharedLocalizationEvent_eventually_of_sublinear
        L K S Cloc hS hKbound hCloc hlargeCloc M hsub
      exact ⟨k₀, fun s hs k hk => hk₀ k (le_trans hs hk)⟩
  have htail := probability_tendsto_one_of_ae_eventually_monotone L.measure A hmono hAE
  have hlower (k : ℝ) :
      L.measure (A k) ≤ L.measure {M | coordinateChangeSharedLocalizationEvent L M K k
        (Cloc * k)} := by
    apply measure_mono
    intro M hM
    exact hM k le_rfl
  have hupper (k : ℝ) :
      L.measure {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)} ≤ 1 := by
    calc
      _ ≤ L.measure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  refine ⟨Cloc, hCloc, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htail tendsto_const_nhds
    (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)

/-- The same common localization events exhaust the canonical horizontal-face Palm section.
The proof transfers the a.s. sublinear-growth statement to the restricted measure and applies
continuity from below there (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (hK : IsCompact K) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧
      Filter.Tendsto
        (fun k : ℝ => (L.measure.restrict physicalPalmSection)
          {M : PlaneHoneycombMatching |
            coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
        atTop (𝓝 ((L.measure.restrict physicalPalmSection) Set.univ)) := by
  obtain ⟨S₀, hKball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : DiagonalPoint)).mp hK.isBounded
  let S := max S₀ 0
  have hS : 0 ≤ S := le_max_right _ _
  have hKbound : ∀ x ∈ K, diagonalRadius x ≤ S := by
    intro x hx
    have hxball0 := hKball hx
    have hdist0 : dist x 0 ≤ S₀ := Metric.mem_closedBall.mp hxball0
    have hdist : dist x 0 ≤ S := hdist0.trans (le_max_left _ _)
    have hdist_eq : dist x 0 = diagonalRadius x := by
      simp [dist_zero_right, diagonalRadius, Prod.norm_def]
    rw [← hdist_eq]
    exact hdist
  have hρ₃ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  let Cloc := (S + 1) * (2 / lozengeOrientationDensity L 2)
  have hCloc : 0 ≤ Cloc := by dsimp [Cloc]; positivity
  have hlargeCloc : S < (lozengeOrientationDensity L 2 / 2) * Cloc := by
    dsimp [Cloc]
    field_simp [ne_of_gt hρ₃]
    nlinarith
  let μPalm := L.measure.restrict physicalPalmSection
  let A : ℝ → Set PlaneHoneycombMatching := fun s =>
    {M | ∀ k ≥ s, coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)}
  have hmono : Monotone A := by
    intro s₁ s₂ hs M hM k hk
    exact hM k (le_trans hs hk)
  have hsub₀ := positive_density_proper_lift_sublinear_growth_unconditional L
  have hsubPalm : ∀ᵐ M ∂μPalm,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) := by
    apply (ae_restrict_iff' physicalPalmSection_measurable).2
    filter_upwards [hsub₀] with M hsub hM
    exact hsub
  have hAE : ∀ᵐ M ∂μPalm, ∃ s₀ : ℝ, ∀ s ≥ s₀, M ∈ A s := by
    filter_upwards [hsubPalm] with M hsub
    obtain ⟨k₀, hk₀⟩ := coordinateChangeSharedLocalizationEvent_eventually_of_sublinear
      L K S Cloc hS hKbound hCloc hlargeCloc M hsub
    exact ⟨k₀, fun s hs k hk => hk₀ k (le_trans hs hk)⟩
  have htail := measure_tendsto_mass_of_ae_eventually_monotone μPalm A hmono hAE
  have hlower (k : ℝ) :
      μPalm (A k) ≤ μPalm {M | coordinateChangeSharedLocalizationEvent L M K k
        (Cloc * k)} := by
    apply measure_mono
    intro M hM
    exact hM k le_rfl
  have hupper (k : ℝ) :
      μPalm {M | coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)} ≤
        μPalm Set.univ := measure_mono (Set.subset_univ _)
  refine ⟨Cloc, hCloc, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htail tendsto_const_nhds
    (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)

/-! ### Statement — localization probability under the Palm restriction

`coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass` states, verbatim:

```lean
theorem coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (hK : IsCompact K) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧
      Filter.Tendsto
        (fun k : ℝ => (L.measure.restrict physicalPalmSection)
          {M : PlaneHoneycombMatching |
            coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
        atTop (𝓝 ((L.measure.restrict physicalPalmSection) Set.univ))
```

- The diagonal law and compact support are `L`, `K`, and `hK`.
- The radius multiplier is chosen once as `Cloc`, before `k` tends to infinity.
- The event is the shared localization event for every test supported in `K`.
- The limit is the total mass of `L` restricted to the canonical Palm section; this is the
  unnormalized form of conditional probability tending to one.
- The proof transfers `positive_density_proper_lift_sublinear_growth_unconditional` to the
  restricted measure and applies continuity from below to the increasing tail events.
-/

/-! ### Statement — shared localization probability

`coordinateChangeSharedLocalizationEvent_probability_tendsto_one` states, verbatim:

```lean
theorem coordinateChangeSharedLocalizationEvent_probability_tendsto_one
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (hK : IsCompact K) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧
      Filter.Tendsto
        (fun k : ℝ => L.measure {M : PlaneHoneycombMatching |
          coordinateChangeSharedLocalizationEvent L M K k (Cloc * k)})
        atTop (𝓝 1)
```

- The stationary ergodic diagonal law is `L`.
- The common compact support is `K`; `hK` is its compactness premise.
- The shared event and its scale-linear localization radius are the predicate
  `coordinateChangeSharedLocalizationEvent ... k (Cloc * k)`.
- The event probabilities tend to one as `k → ∞`; `Cloc` is chosen before the limit.
- Source: §6.1 [`sec:quantitative-coordinate-change`]. The pathwise estimate uses the exact
  a.s. sublinear-growth theorem `positive_density_proper_lift_sublinear_growth_unconditional`.
- The increasing sets used in the proof are tail events, since the displayed scale-specific
  event includes rescaling and is not itself monotone in `k`.
-/

/-- A single shared event implies every test-specific localization event for tests vanishing
outside the same compact set. The proof does not alter the deterministic coordinate-error bound.
-/
theorem coordinateChangeSharedLocalizationEvent_implies_testEvent
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (K : Set DiagonalPoint) (k R : ℝ) (F : DiagonalPoint → ℝ)
    (hFsupport : ∀ x, x ∉ K → F x = 0)
    (hshared : coordinateChangeSharedLocalizationEvent L M K k R) :
    coordinateChangeErrorLocalizationEvent L M F k R := by
  intro t ht
  obtain ⟨hphysical, hlinear⟩ := hshared t ht
  constructor
  · intro r hr
    exact hFsupport _ (hphysical r hr)
  · exact hFsupport _ hlinear

/-- One shared localization event supplies the deterministic coordinate-error estimate for
every smooth test supported in `K`, with constants uniform over the stated C¹ bound. The event
has no test-function binder (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem eq_coordinate_error_second_moment_of_sharedLocalization
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (K : Set DiagonalPoint)
    (k Ctest Cloc : ℝ) (hk : 0 < k)
    (hCtest : 0 ≤ Ctest) (hCloc : 0 ≤ Cloc)
    (hshared : coordinateChangeSharedLocalizationEvent L M K k (Cloc * k))
    (hFsupport : ∀ F : DiagonalPoint → ℝ, ∀ x, x ∉ K → F x = 0) :
    ∀ (F : DiagonalPoint → ℝ),
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
        Ctest / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) (Cloc * k),
          |coordinateChangeCenteredHeight L M t| ^ 2 := by
  intro F hF hcompact hzero hLip
  apply eq_coordinate_error_second_moment L M hM F k Ctest Cloc
    hF hcompact hzero hk hCtest hCloc hLip
  exact coordinateChangeSharedLocalizationEvent_implies_testEvent
    L M K k (Cloc * k) F (hFsupport F) hshared

/-! ### Statement — common-event coordinate error bound

`eq_coordinate_error_second_moment_of_sharedLocalization` states, verbatim:

```lean
theorem eq_coordinate_error_second_moment_of_sharedLocalization
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (K : Set DiagonalPoint)
    (k Ctest Cloc : ℝ) (hk : 0 < k)
    (hCtest : 0 ≤ Ctest) (hCloc : 0 ≤ Cloc)
    (hshared : coordinateChangeSharedLocalizationEvent L M K k (Cloc * k))
    (hFsupport : ∀ F : DiagonalPoint → ℝ, ∀ x, x ∉ K → F x = 0) :
    ∀ (F : DiagonalPoint → ℝ),
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
        Ctest / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) (Cloc * k),
          |coordinateChangeCenteredHeight L M t| ^ 2
```

- The Palm realization and source support are `M`, `hM`, and `K`.
- Scale and uniform test bounds are `k`, `Ctest`, and `Cloc`; their sign and positivity fields are `hk`, `hCtest`, and `hCloc`.
- One test-independent localization event is `hshared`; the support implication `hFsupport` is uniform in `F`.
- The source smoothness, compact support, zero integral, and C¹ bound appear as the four hypotheses in the final `∀ F` clause.
- The coordinate-error estimate is the conclusion, with the same local height-square integral as `eq:coordinate-error-second-moment`.
- This packages the uniform deterministic step. A probability estimate for `hshared` remains a separate part of the proof of Proposition 6.6 [`prop:physical-height-transfer`].
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

/-! ### Statement — shared localization event

`coordinateChangeSharedLocalizationEvent_implies_testEvent` states, verbatim:

```lean
theorem coordinateChangeSharedLocalizationEvent_implies_testEvent
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (K : Set DiagonalPoint) (k R : ℝ) (F : DiagonalPoint → ℝ)
    (hFsupport : ∀ x, x ∉ K → F x = 0)
    (hshared : coordinateChangeSharedLocalizationEvent L M K k R) :
    coordinateChangeErrorLocalizationEvent L M F k R
```

- Law and matching: `L` and `M`.
- Fixed support set and scale/radius: `K`, `k`, and `R`.
- Test function: `F`, with support condition `hFsupport`.
- One common localization event: `hshared`; it contains no test-function binder.
- Resulting source localization premise: `coordinateChangeErrorLocalizationEvent ...`.
- This is the deterministic shared-event step. The probability estimate for this event from
  sublinear growth remains a separate part of the proof of Proposition 6.6 [`prop:physical-height-transfer`].
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
