-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedDisplacement

/-! # The exact annealed witness normalization

Eq. (6.24) [`eq:annealed-displacement-witness`]. The normalization is `N₀/n²`,
with the triangle average defined in `HmsosPhysicalLocalLimitWitnessAverage`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section
local instance hmsosAnnealedDisplacementBoundReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤
local instance hmsosAnnealedDisplacementBoundVertexFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- Exact real-valued annealing of a quenched bound with constant `C`.
This helper keeps the quenched ingredient explicit; the next theorem
supplies it with the proved complete-fiber inequality. -/
theorem hmsosAnnealedDisplacement_real_le_of_quenched {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square),
      (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          ENNReal.ofReal C + if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β*r) then 1 else 0) :
    (hmsosAnnealedDisplacementMass β hβ ν r).toReal ≤ C +
      (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
        hmsosWitnessAlpha β hR ν (historyBudget β*r) := by
  let a : ENNReal := ((n : ℕ)^2 : ENNReal)
  let S : ENNReal := ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
    ν (hmsosReconstructionWitnessEvent β hR x (historyBudget β*r))
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast pow_ne_zero 2 n.ne_zero
  have hai : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  have ha : a ≠ ⊤ := by dsimp [a]; finiteness
  have hS : S ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun x _ => measure_ne_top ν _)
  have hAC : a * ENNReal.ofReal C ≠ ⊤ := by finiteness
  have hhalf : (2 : ENNReal)⁻¹ * S ≠ ⊤ := by finiteness
  have hbound := hmsosAnnealedDisplacementMass_le_of_quenched β hβ hR ν r
    (ENNReal.ofReal C) hq
  have hfin : a⁻¹ * (a * ENNReal.ofReal C + (2 : ENNReal)⁻¹*S) ≠ ⊤ := by finiteness
  have ht : (hmsosAnnealedDisplacementMass β hβ ν r).toReal ≤
      (a⁻¹ * (a * ENNReal.ofReal C + (2 : ENNReal)⁻¹*S)).toReal :=
    ENNReal.toReal_mono hfin hbound
  have hnorm :
      (a⁻¹ * (a * ENNReal.ofReal C + (2 : ENNReal)⁻¹*S)).toReal = C +
        (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
          hmsosWitnessAlpha β hR ν (historyBudget β*r) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add hAC hhalf]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofNat]
    dsimp [a,S]
    rw [ENNReal.toReal_sum (fun x _ => measure_ne_top ν _)]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast]
    unfold hmsosWitnessAlpha
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    have harea : (torusArea n Θ₁ Θ₂ : ℝ) ≠ 0 := by
      unfold torusArea
      have hnpos := n.pos
      have h₁ := Θ₁.pos
      have h₂ := Θ₂.pos
      positivity
    field_simp
    <;> ring
  exact ht.trans_eq hnorm

/-- The independent-uniform-square clause of
`eq:annealed-displacement-witness`: an arbitrary reference law, its actual
complete periodic fiber, and the exact `N₀/n²` witness coefficient.
No quenched probability estimate is assumed. -/
theorem hmsosAnnealedDisplacementWitness_uniform :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)), IsProbabilityMeasure ν →
          ∀ r : ℕ, 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          (hmsosAnnealedDisplacementMass β (hβ₀.trans hβ) ν r).toReal ≤
            50 * Real.exp (-β*r/4) +
              (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                hmsosWitnessAlpha β hR ν (historyBudget β*r) := by
  obtain ⟨β₀,hβ₀,hquenched⟩ := hmsosQuenchedDisplacementWitness_periodic
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ
  obtain ⟨hR,hq⟩ := hquenched β hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ν hν r hr hrΘ
  letI := hν
  exact hmsosAnnealedDisplacement_real_le_of_quenched β (hβ₀.trans hβ) hR ν r
    (50*Real.exp (-β*r/4)) (by positivity)
    (fun φ z => hq n Θ₁ Θ₂ φ z r hr hrΘ)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosAnnealedDisplacement_real_le_of_quenched`

```lean
theorem hmsosAnnealedDisplacement_real_le_of_quenched {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hR : 2 ≤ historyRadius β)
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square),
      (hmsosCompleteFiberPMF β hβ φ).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          ENNReal.ofReal C + if φ ∈ hmsosReconstructionWitnessEvent β hR
            (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β*r) then 1 else 0) :
    (hmsosAnnealedDisplacementMass β hβ ν r).toReal ≤ C +
      (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
        hmsosWitnessAlpha β hR ν (historyBudget β*r)
```

### `hmsosAnnealedDisplacementWitness_uniform`

```lean
theorem hmsosAnnealedDisplacementWitness_uniform :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)), IsProbabilityMeasure ν →
          ∀ r : ℕ, 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          (hmsosAnnealedDisplacementMass β (hβ₀.trans hβ) ν r).toReal ≤
            50 * Real.exp (-β*r/4) +
              (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                hmsosWitnessAlpha β hR ν (historyBudget β*r)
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
