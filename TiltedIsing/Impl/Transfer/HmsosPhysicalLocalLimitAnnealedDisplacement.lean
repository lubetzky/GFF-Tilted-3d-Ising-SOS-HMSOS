-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessIncidence

/-! # Annealed displacement at an independent uniform physical square

The reference carrier is given
its full discrete sigma algebra. The mass integrates the actual complete
fiber probability, then averages over the `n²` physical base squares.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section
local instance hmsosAnnealedDisplacementReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤
local instance hmsosAnnealedDisplacementVertexFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

private theorem reference_measurable {n Θ₁ Θ₂ : ℕ+} {α : Type*} [MeasurableSpace α]
    (f : PeriodicFootprintReference n Θ₁ Θ₂ → α) : Measurable f := by
  intro s hs
  trivial

/-- The probability of displacement at least `r` after sampling the
reference from `ν`, its complete normalized fiber, and an independent
uniform physical base square. All wrapping atoms remain in the law. -/
def hmsosAnnealedDisplacementMass {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) (r : ℕ) : ENNReal :=
  ((n : ℕ)^2 : ENNReal)⁻¹ *
    ∫⁻ φ, ∑ z : HmsosPhysicalBaseSquares n,
      (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ (hmsosPhysicalBaseSquare z)).natAbs} ∂ν

private theorem sum_indicator_eq_card {α : Type*} [Fintype α] (p : α → Prop) :
    (∑ a : α, if p a then 1 else 0 : ENNReal) = Fintype.card {a // p a} := by
  classical
  rw [Fintype.card_subtype]
  exact Finset.sum_boole p Finset.univ

/-- Pointwise physical-face witness count, in the summation form needed
before integrating over an arbitrary reference law. -/
theorem hmsosWitness_physical_indicator_sum {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) :
    (∑ z : HmsosPhysicalBaseSquares n,
      if φ ∈ hmsosReconstructionWitnessEvent β hR
        (hmsosPhysicalColumnTriangle φ z true) s then 1 else 0 : ENNReal) ≤
    (2 : ENNReal)⁻¹ * ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      if φ ∈ hmsosReconstructionWitnessEvent β hR x s then 1 else 0 := by
  rw [sum_indicator_eq_card, sum_indicator_eq_card]
  have hc := hmsosReconstructionWitness_physical_incidence φ β hR s
  have hh : (2 : ENNReal) *
      (Fintype.card {z : HmsosPhysicalBaseSquares n //
        φ ∈ hmsosReconstructionWitnessEvent β hR
          (hmsosPhysicalColumnTriangle φ z true) s} : ENNReal) ≤
      Fintype.card {x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) //
        φ ∈ hmsosReconstructionWitnessEvent β hR x s} := by exact_mod_cast hc
  calc
    _ = (2 : ENNReal)⁻¹ * (2 * _) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh bot_le

/-- Integrating the quenched inequality produces the exact annealed
mass bound before converting ENNReal probabilities to real numbers. -/
theorem hmsosAnnealedDisplacementMass_le_of_quenched {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (r : ℕ) (C : ENNReal)
    (hq : ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square),
      (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          C + if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β*r) then 1 else 0) :
    hmsosAnnealedDisplacementMass β hβ ν r ≤
      ((n : ℕ)^2 : ENNReal)⁻¹ *
        (((n : ℕ)^2 : ENNReal) * C + (2 : ENNReal)⁻¹ *
          ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
            ν (hmsosReconstructionWitnessEvent β hR x (historyBudget β*r))) := by
  let a : ENNReal := ((n : ℕ)^2 : ENNReal)
  let s := historyBudget β*r
  have hpoint (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
      (∑ z : HmsosPhysicalBaseSquares n,
        (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
          {σ | r ≤ (hmsosCompleteFiberDisplacement σ (hmsosPhysicalBaseSquare z)).natAbs}) ≤
        a*C + (2 : ENNReal)⁻¹ *
          ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
            if φ ∈ hmsosReconstructionWitnessEvent β hR x s then 1 else 0 := by
    calc
      _ ≤ ∑ z : HmsosPhysicalBaseSquares n,
          (C + if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnTriangle φ z true) s then 1 else 0) :=
        Finset.sum_le_sum fun z _ => hq φ (hmsosPhysicalBaseSquare z)
      _ = a*C + ∑ z : HmsosPhysicalBaseSquares n,
          if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnTriangle φ z true) s then 1 else 0 := by
        rw [Finset.sum_add_distrib]
        simp [a,HmsosPhysicalBaseSquares,pow_two]
      _ ≤ _ := add_le_add_right (hmsosWitness_physical_indicator_sum φ β hR s) _
  have hI : (∫⁻ φ, a*C + (2 : ENNReal)⁻¹ *
        ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
          if φ ∈ hmsosReconstructionWitnessEvent β hR x s then 1 else 0 ∂ν) =
      a*C + (2 : ENNReal)⁻¹ * ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
        ν (hmsosReconstructionWitnessEvent β hR x s) := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (reference_measurable _),
      lintegral_finsetSum _ (fun _ _ => reference_measurable _)]
    congr 2
    apply Finset.sum_congr rfl
    intro x hx
    have hi := lintegral_indicator_one
      (μ := ν) (s := hmsosReconstructionWitnessEvent β hR x s) (show MeasurableSet _ from trivial)
    exact hi
  exact mul_le_mul_of_nonneg_left ((lintegral_mono hpoint).trans_eq hI) bot_le

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosWitness_physical_indicator_sum`

```lean
theorem hmsosWitness_physical_indicator_sum {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) :
    (∑ z : HmsosPhysicalBaseSquares n,
      if φ ∈ hmsosReconstructionWitnessEvent β hR
        (hmsosPhysicalColumnTriangle φ z true) s then 1 else 0 : ENNReal) ≤
    (2 : ENNReal)⁻¹ * ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      if φ ∈ hmsosReconstructionWitnessEvent β hR x s then 1 else 0
```

### `hmsosAnnealedDisplacementMass_le_of_quenched`

```lean
theorem hmsosAnnealedDisplacementMass_le_of_quenched {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (r : ℕ) (C : ENNReal)
    (hq : ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square),
      (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          C + if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β*r) then 1 else 0) :
    hmsosAnnealedDisplacementMass β hβ ν r ≤
      ((n : ℕ)^2 : ENNReal)⁻¹ *
        (((n : ℕ)^2 : ENNReal) * C + (2 : ENNReal)⁻¹ *
          ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
            ν (hmsosReconstructionWitnessEvent β hR x (historyBudget β*r)))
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
