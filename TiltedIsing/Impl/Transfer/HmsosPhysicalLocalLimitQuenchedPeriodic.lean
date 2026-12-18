-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedWitness

/-! # Periodic quenched displacement: no normalization hypothesis

This is the full periodic branch
needed by the annealed estimate. The planar allowed-family branch of
§6.3.2 [`sec:physical-local-limit`] is not asserted by this module.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter
open scoped Classical
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section

/-- A uniform normalization threshold for all complete periodic fibers.
It comes from the proved unrestricted quotient Boltzmann summability. -/
def hmsosCompleteFiberNormalizationThreshold : ℝ :=
  quotientFiberBoltzmannWeight_summable.choose

/-- Normalization of the complete HMSOS fiber follows from the
unrestricted quotient theorem, uniformly in the reference and periods. -/
theorem hmsosCompleteFiber_weight_summable
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :=
  quotientFiberBoltzmannWeight_summable.choose_spec β _ _ hβ

/-- The complete normalized physical-fiber law, with the normalization
certificate derived internally from the temperature regime. -/
def hmsosCompleteFiberPMF (β : ℝ)
    (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    PMF (HmsosPeriodicCompleteFiberState φ) :=
  hmsosPeriodicCompleteFiberPMF_of_summable β φ (hmsosCompleteFiber_weight_summable β hβ φ)

/-- The periodic complete-fiber quenched displacement-witness estimate.
All constants and the temperature threshold precede the periods,
reference, physical base square and radius. Summability and the witness
radius certificate are proved, and are not additional hypotheses. -/
theorem hmsosQuenchedDisplacementWitness_periodic :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
          (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
        (hmsosCompleteFiberPMF β (hβ₀.trans hβ) φ).toOuterMeasure
          {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
            ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
              if φ ∈ hmsosReconstructionWitnessEvent β hR
                (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
              then 1 else 0 := by
  obtain ⟨βtail,htail⟩ := hmsosCompleteFiber_quenched_displacement_witness
  obtain ⟨βradius,hradius⟩ := eventually_atTop.1 (historyScales 1 (by norm_num))
  let β₀ := max hmsosCompleteFiberNormalizationThreshold (max βtail βradius)
  have hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β₀ := le_max_left _ _
  refine ⟨β₀,hnorm,?_⟩
  intro β hβ
  have hb : max βtail βradius ≤ β := (le_max_right _ _).trans hβ
  have hR : 2 ≤ historyRadius β :=
    (hradius β ((le_max_right _ _).trans hb)).2.2.2.2.2.1
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ φ z r hr hrΘ
  exact htail β ((le_max_left _ _).trans hb) hR n Θ₁ Θ₂ φ
    (hmsosCompleteFiber_weight_summable β (hnorm.trans hβ) φ) z r hr hrΘ

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosCompleteFiber_weight_summable`

```lean
theorem hmsosCompleteFiber_weight_summable
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
```

### `hmsosQuenchedDisplacementWitness_periodic`

```lean
theorem hmsosQuenchedDisplacementWitness_periodic :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
          (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
        (hmsosCompleteFiberPMF β (hβ₀.trans hβ) φ).toOuterMeasure
          {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
            ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
              if φ ∈ hmsosReconstructionWitnessEvent β hR
                (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
              then 1 else 0
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
