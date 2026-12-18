-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLawIdentification
public import TiltedIsing.Impl.Ising.JointCutoffJointWindow
public import TiltedIsing.Impl.Ising.MultipleSurfacesCutoffTV

/-! # Removing the one-surface conditioning after a joint comparison

This is the total-variation contraction step in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`].
The model-specific input is the cost of conditioning on `K = 1`; the conclusion remains valid
after applying any measurable observation, including erasure, common rooting, and restriction
to a fixed spin window.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris

/-- **Conditional statement — `prop:ising-joint-cutoff#remove-multiple-surfaces`**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem isingJointCutoff_removeMultipleSurfaces_of_jointBounds
    {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (observe : α → β) (hobserve : Measurable observe)
    (δ ε : ℝ)
    (hconditioning : jointLimitTV μ ν ≤ δ)
    (hjoint : jointLimitTV (ν.map observe) ρ ≤ ε) :
    jointLimitTV (μ.map observe) ρ ≤ δ + ε
```

Source correspondence:
* `μ` is the unconditioned finite-cylinder law and `ν` is its `K = 1` conditional law.
* `hconditioning` is the total-variation cost of conditioning, bounded by the multiple-surface
  probability in `prop:ising-multiple-surfaces`.
* `observe` is any measurable joint observation; the source uses erasure, rooting, and spin-window
  restriction.
* `hjoint` is the `K = 1` joint comparison from `#joint-window`.
* The conclusion removes `K = 1` conditioning and adds the two total-variation errors.

The declaration is a conditional transfer helper (`..._of_jointBounds`), not by itself the
source node: the source-specific conditioning and `K = 1` comparison must be supplied by their
respective graph dependencies. -/
theorem isingJointCutoff_removeMultipleSurfaces_of_jointBounds
    {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (observe : α → β) (hobserve : Measurable observe)
    (δ ε : ℝ)
    (hconditioning : jointLimitTV μ ν ≤ δ)
    (hjoint : jointLimitTV (ν.map observe) ρ ≤ ε) :
    jointLimitTV (μ.map observe) ρ ≤ δ + ε := by
  have hμmap : IsProbabilityMeasure (μ.map observe) := by infer_instance
  have hνmap : IsProbabilityMeasure (ν.map observe) := by infer_instance
  letI := hμmap
  letI := hνmap
  calc
    jointLimitTV (μ.map observe) ρ ≤
        jointLimitTV (μ.map observe) (ν.map observe) +
          jointLimitTV (ν.map observe) ρ :=
      matchingSectorJointLimitTV_triangle (μ.map observe) (ν.map observe) ρ
    _ ≤ jointLimitTV μ ν + jointLimitTV (ν.map observe) ρ :=
      add_le_add (matchingSectorJointLimitTV_map_le μ ν observe hobserve) le_rfl
    _ ≤ δ + ε := add_le_add hconditioning hjoint

/-- Conditioning a finite discrete probability law on an event changes its full-`ℓ¹` law by
exactly twice the probability of the complement. `hν` records the conditional singleton masses;
this is the event-level input supplied by the Gibbs law conditioned on `K = 1`. -/
theorem jointLimitTV_le_two_complement_of_conditionedAtoms
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set α) [DecidablePred (fun a : α => a ∈ A)]
    (hA : MeasurableSet A) (hAp : 0 < μ.real A)
    (hν : ∀ a, ν.real {a} = if a ∈ A then μ.real {a} / μ.real A else 0) :
    jointLimitTV μ ν ≤ 2 * μ.real Aᶜ := by
  classical
  let p : ℝ := μ.real A
  let S : Finset α := Finset.univ.filter (fun a => a ∈ A)
  let T : Finset α := Finset.univ.filter (fun a => a ∉ A)
  have hp : 0 < p := hAp
  have hpone : p ≤ 1 := by dsimp [p]; exact measureReal_le_one
  have hcompl : μ.real Aᶜ = 1 - p := by
    simpa [p] using (probReal_compl_eq_one_sub (μ := μ) hA)
  have hSset : (S : Set α) = A := by
    ext a
    simp [S]
  have hTset : (T : Set α) = Aᶜ := by
    ext a
    simp [T]
  have hsumS : (∑ a ∈ S, μ.real {a}) = p := by
    simpa [p, hSset] using (sum_measureReal_singleton (μ := μ) S)
  have hsumT : (∑ a ∈ T, μ.real {a}) = μ.real Aᶜ := by
    simpa [hTset] using (sum_measureReal_singleton (μ := μ) T)
  have hinv : 1 ≤ p⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hp).2
    simpa using hpone
  let f : α → ℝ := fun a => |μ.real {a} - ν.real {a}|
  have hinside (a : α) (ha : a ∈ S) :
      f a = μ.real {a} * (p⁻¹ - 1) := by
    have haA : a ∈ A := (Finset.mem_filter.mp ha).2
    have hmass := hν a
    rw [if_pos haA] at hmass
    have hdiff : μ.real {a} - μ.real {a} / p =
        -(μ.real {a} * (p⁻¹ - 1)) := by
      field_simp [ne_of_gt hp]
      ring
    dsimp [f, p]
    rw [hmass, hdiff, abs_neg, abs_of_nonneg]
    exact mul_nonneg (measureReal_nonneg) (sub_nonneg.mpr hinv)
  have houtside (a : α) (ha : a ∈ T) : f a = μ.real {a} := by
    have haA : a ∉ A := (Finset.mem_filter.mp ha).2
    have hmass := hν a
    rw [if_neg haA] at hmass
    simp [f, hmass, abs_of_nonneg measureReal_nonneg]
  have hsplit :
      (∑ a ∈ S, f a) + (∑ a ∈ T, f a) = ∑ a, f a := by
    simpa [S, T] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
        (fun a => a ∈ A) f)
  unfold jointLimitTV
  rw [tsum_fintype]
  rw [← hsplit]
  have hinsideSum :
      (∑ a ∈ S, f a) = p * (p⁻¹ - 1) := by
    calc
      _ = ∑ a ∈ S, μ.real {a} * (p⁻¹ - 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hinside a ha
      _ = (∑ a ∈ S, μ.real {a}) * (p⁻¹ - 1) := by rw [Finset.sum_mul]
      _ = p * (p⁻¹ - 1) := by rw [hsumS]
  have houtsideSum : (∑ a ∈ T, f a) = μ.real Aᶜ := by
    calc
      _ = ∑ a ∈ T, μ.real {a} := by
        apply Finset.sum_congr rfl
        intro a ha
        exact houtside a ha
      _ = μ.real Aᶜ := hsumT
  rw [hinsideSum, houtsideSum, hcompl]
  have hpinv : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith [hpinv]

/-- Remove the one-sheet conditioning from a joint observation. The input `hjoint` is the
`K = 1` comparison from `#joint-window`; `hν` identifies the conditioned Gibbs atoms and the
complement probability is the multiple-surface event. -/
theorem isingJointCutoff_removeMultipleSurfaces_of_conditionedAtoms
    {α β : Type*} [Fintype α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (A : Set α) [DecidablePred (fun a : α => a ∈ A)]
    (hA : MeasurableSet A) (hAp : 0 < μ.real A)
    (hν : ∀ a, ν.real {a} = if a ∈ A then μ.real {a} / μ.real A else 0)
    (observe : α → β) (hobserve : Measurable observe)
    (ε : ℝ) (hjoint : jointLimitTV (ν.map observe) ρ ≤ ε) :
    jointLimitTV (μ.map observe) ρ ≤ 2 * μ.real Aᶜ + ε := by
  have hconditioning := jointLimitTV_le_two_complement_of_conditionedAtoms
    μ ν A hA hAp hν
  exact isingJointCutoff_removeMultipleSurfaces_of_jointBounds μ ν ρ
    observe hobserve (2 * μ.real Aᶜ) ε hconditioning hjoint

private theorem isingLawOfWeights_map
    {α Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (w : α → ℝ) (f : α → Ω) (g : Ω → Ψ) (hg : Measurable g) :
    (isingLawOfWeights w f).map g = isingLawOfWeights w (g ∘ f) := by
  classical
  ext E hE
  rw [Measure.map_apply hg hE,
    isingLawOfWeights_apply w f (g ⁻¹' E) (hg hE),
    isingLawOfWeights_apply w (g ∘ f) E hE]
  have hnum :
      (∑' a, (g ⁻¹' E).indicator (fun _ => ENNReal.ofReal (w a)) (f a)) =
        ∑' a, E.indicator (fun _ => ENNReal.ofReal (w a)) (g (f a)) := by
    apply tsum_congr
    intro a
    by_cases h : g (f a) ∈ E <;> simp [Set.indicator, h]
  rw [hnum]
  simp only [Function.comp_apply]

private theorem isingLawOfWeights_indicator_subtype
    {α Ω : Type*} [MeasurableSpace Ω]
    (P : α → Prop) [DecidablePred P] (w : α → ℝ) (f : α → Ω) :
    isingLawOfWeights (fun a => if P a then w a else 0) f =
      isingLawOfWeights (fun a : {x // P x} => w a.1) (f ∘ Subtype.val) := by
  classical
  ext E hE
  rw [isingLawOfWeights_apply _ _ _ hE, isingLawOfWeights_apply _ _ _ hE]
  have hden : (∑' a : α, ENNReal.ofReal (if P a then w a else 0)) =
      ∑' a : {x // P x}, ENNReal.ofReal (w a.1) := by
    calc
      _ = ∑' a : α, ({a : α | P a}).indicator
          (fun x => ENNReal.ofReal (w x)) a := by
            apply tsum_congr
            intro a
            by_cases h : P a <;> simp [h]
      _ = _ := (tsum_subtype {a : α | P a}
        (fun a : α => ENNReal.ofReal (w a))).symm
  have hnum : (∑' a : α,
      E.indicator (fun _ => ENNReal.ofReal (if P a then w a else 0)) (f a)) =
      ∑' a : {x // P x},
        E.indicator (fun _ => ENNReal.ofReal (w a.1)) (f a.1) := by
    calc
      _ = ∑' a : α, ({a : α | P a}).indicator
          (fun x => E.indicator (fun _ => ENNReal.ofReal (w x)) (f x)) a := by
            apply tsum_congr
            intro a
            by_cases h : P a <;> simp [h]
      _ = _ := (tsum_subtype {a : α | P a}
        (fun a : α => E.indicator (fun _ => ENNReal.ofReal (w a)) (f a))).symm
  rw [hden, hnum]
  simp only [Function.comp_apply]

/-- In a finite Ising cylinder, passing from the full Gibbs law to its conditional
K = 1 law changes the joint rooted-interface/window law by at most twice the probability
of K ≠ 1. This is the concrete contraction step in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]; the factor two
matches jointLimitTV's full-l1 convention. -/
theorem isingJointCutoff_finiteCylinder_removeMultipleSurfaces_aux
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    IsProbabilityMeasure (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ∧
    jointLimitTV (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A)
      (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ≤
      2 * (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).real
        {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1} := by
  classical
  let α := TiltedIsing.Impl.Ising.PairRemovalConfig n Θ₁ Θ₂ M
  let P (σ : α) := TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1
  let w (σ : α) := Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  let wc (σ : α) := if P σ then w σ else 0
  let f : α → IsingRootedSpinWindow n Θ₁ Θ₂ A := isingJointCutoffWindowObserve A
  let μ : Measure α := isingLawOfWeights w id
  let ν : Measure α := isingLawOfWeights wc id
  letI : Fintype α := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  have hw : ∀ σ : α, 0 ≤ w σ := fun _ => (Real.exp_pos _).le
  have hws : Summable w := Summable.of_finite
  have hZ : (∑' σ : α, w σ) = pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    rw [tsum_fintype]
    rfl
  have hZpos : 0 < ∑' σ : α, w σ := by
    rw [hZ]
    letI : Fintype α := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
    obtain ⟨σ, hσ, _⟩ :=
      TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    let s : α := ⟨σ, hσ⟩
    unfold pairRemovalPartitionFunction
    apply Finset.sum_pos
    · intro τ hτ
      exact Real.exp_pos _
    · exact ⟨s, Finset.mem_univ _⟩
  have hwc : ∀ σ : α, 0 ≤ wc σ := by
    intro σ
    simp only [wc]
    split_ifs <;> positivity
  have hwcs : Summable wc := Summable.of_finite
  have hS : (∑' σ : α, wc σ) =
      multipleSurfacesKOneWeight n Θ₁ Θ₂ M β := by
    rw [tsum_fintype]
    unfold multipleSurfacesKOneWeight
    rw [Finset.sum_filter]
  have hsub : (∑' σ : {σ : α // P σ}, w σ.1) = ∑' σ : α, wc σ := by
    calc
      _ = ∑' σ : α, ({σ : α | P σ}.indicator w) σ :=
        tsum_subtype {σ : α | P σ} w
      _ = ∑' σ : α, wc σ := by
        apply tsum_congr
        intro σ
        by_cases hP : P σ <;> simp [Set.indicator, wc, hP]
  have hSpos : 0 < ∑' σ : α, wc σ := by
    rw [hS]
    exact multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ M β
  letI : IsProbabilityMeasure μ :=
    isingLawOfWeights_probability w id hw hws hZpos
  letI : IsProbabilityMeasure ν :=
    isingLawOfWeights_probability wc id hwc hwcs hSpos
  have hA : MeasurableSet {σ : α | P σ} :=
    (Set.toFinite {σ : α | P σ}).measurableSet
  have hμA : μ.real {σ : α | P σ} =
      multipleSurfacesKOneWeight n Θ₁ Θ₂ M β /
        pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    rw [isingLawOfWeights_real_apply w id {σ : α | P σ} hA hw hws]
    change (∑' σ : α, ({σ : α | P σ}.indicator w) σ) /
        (∑' σ : α, w σ) = _
    rw [show (∑' σ : α, ({σ : α | P σ}.indicator w) σ) =
        ∑' σ : {σ : α // P σ}, w σ.1 by
      exact (tsum_subtype {σ : α | P σ} w).symm]
    rw [hsub, hS, hZ]
  have hAp : 0 < μ.real {σ : α | P σ} := by
    rw [hμA]
    exact div_pos (multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ M β)
      (by rw [← hZ]; exact hZpos)
  have hPart : 0 < pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    rw [← hZ]
    exact hZpos
  have hνatoms : ∀ σ : α,
      ν.real {σ} = if P σ then μ.real {σ} / μ.real {τ : α | P τ} else 0 := by
    intro σ
    have hsingleton (g : α → ℝ) :
        (∑' τ : α, (id ⁻¹' ({σ} : Set α)).indicator g τ) = g σ := by
      rw [tsum_fintype]
      simp only [Set.preimage_id, Set.indicator, Set.mem_singleton_iff]
      exact Fintype.sum_ite_eq' σ g
    have hμatom : μ.real {σ} = w σ / ∑' τ : α, w τ := by
      rw [isingLawOfWeights_real_apply w id {σ} (MeasurableSet.singleton σ) hw hws]
      rw [hsingleton w]
    by_cases hP : P σ
    · have hνatom : ν.real {σ} = w σ / ∑' τ : α, wc τ := by
        rw [isingLawOfWeights_real_apply wc id {σ} (MeasurableSet.singleton σ) hwc hwcs]
        rw [hsingleton wc]
        simp [wc, hP]
      rw [if_pos hP, hνatom, hμatom, hμA, hS, hZ]
      field_simp [ne_of_gt (multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ M β),
        ne_of_gt hPart] <;> ring
    · rw [if_neg hP]
      rw [isingLawOfWeights_real_apply wc id {σ} (MeasurableSet.singleton σ) hwc hwcs]
      have hnum :
          (∑' τ : α, (id ⁻¹' ({σ} : Set α)).indicator wc τ) = 0 := by
        rw [hsingleton wc]
        simp [wc, hP]
      rw [hnum]
      simp
  have hcond := jointLimitTV_le_two_complement_of_conditionedAtoms
    μ ν {σ : α | P σ} hA hAp hνatoms
  have hf : Measurable f := Measurable.of_discrete
  have hμeq : isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M = μ := by
    unfold isingFiniteCylinderConfigGibbsLaw μ
    exact isingLawOfWeights_exp_energy
      (fun σ : α => (TiltedIsing.isingEnergy n σ.1 : ℝ)) id β
  have hfull : isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A = μ.map f := by
    unfold isingFiniteCylinderJointWindowLaw
    rw [hμeq]
  have hconditioned :
      ν.map f = isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A := by
    unfold ν isingOneSheetCylinderJointWindowLaw
    rw [isingLawOfWeights_map wc id f hf]
    simp only [Function.comp_id]
    rw [isingLawOfWeights_indicator_subtype P w f]
    rfl
  refine ⟨by rw [← hconditioned]; infer_instance, ?_⟩
  rw [hfull, ← hconditioned]
  calc
    jointLimitTV (μ.map f) (ν.map f) ≤ jointLimitTV μ ν :=
      matchingSectorJointLimitTV_map_le μ ν f hf
    _ ≤ 2 * μ.real {σ : α | ¬ P σ} := hcond
    _ = 2 * (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).real
        {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1} := by
      rw [← hμeq]

/-- In a finite Ising cylinder, passing from the full Gibbs law to its conditional
K = 1 law changes the joint rooted-interface/window law by at most twice the probability
of K ≠ 1 (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingJointCutoff_finiteCylinder_removeMultipleSurfaces
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    jointLimitTV (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A)
      (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ≤
      2 * (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).real
        {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1} :=
  (isingJointCutoff_finiteCylinder_removeMultipleSurfaces_aux β n Θ₁ Θ₂ M A).2

instance isingOneSheetCylinderJointWindowLaw_isProbabilityMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    IsProbabilityMeasure (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) :=
  (isingJointCutoff_finiteCylinder_removeMultipleSurfaces_aux β n Θ₁ Θ₂ M A).1

/- Statement — isingJointCutoff_finiteCylinder_removeMultipleSurfaces
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

theorem isingJointCutoff_finiteCylinder_removeMultipleSurfaces
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    jointLimitTV (isingFiniteCylinderJointWindowLaw β n Θ₁ Θ₂ M A)
      (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A) ≤
      2 * (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).real
        {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1}

* Finite-cylinder joint law and conditional one-sheet law are the two measures in the
  conclusion.
* The complement event K ≠ 1 is the probability factor on the right.
* The factor two is full-l1 jointLimitTV; half-TV equals the event probability.
-/

end TiltedIsing.Impl.Ising
