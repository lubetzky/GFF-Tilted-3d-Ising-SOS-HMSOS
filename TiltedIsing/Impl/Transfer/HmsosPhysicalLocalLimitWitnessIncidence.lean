-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessColumnCounting

/-! # The exact two-triangle incidence bound for annealing

Each bad physical base face contributes two distinct
bad reference triangles. No stationarity premise is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- The source witness event on a horizontal reference lozenge is the
same for the black and white triangle above its physical base square. -/
theorem hmsosReconstructionWitnessEvent_column_colors {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) (z : HmsosPhysicalBaseSquares n) :
    φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z true) s ↔
      φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z false) s := by
  let q := hmsosPhysicalColumnReferencePlaquette φ (hmsosPhysicalBaseSquare z)
  let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)
  have hp := hmsosReconstructionWitnessEvent_lozenge_pair φ β hR s q
  have ho : t.2 = 2 := hmsosPhysicalColumnReferencePlaquette_orientation φ _
  have hb : t.1.2 = true := rfl
  have hw : quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 = (t.1.1,false) := by
    simp [quotientNeighbor,ho,hb,honeycombOffset]
    exact ⟨0,0,map_zero _⟩
  dsimp only at hp
  change φ ∈ hmsosReconstructionWitnessEvent β hR t.1 s ↔
    φ ∈ hmsosReconstructionWitnessEvent β hR
      (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) s at hp
  rw [hw] at hp
  exact hp

/-- Twice the number of bad horizontal base faces is at most the number
of bad elementary reference triangles. This is the pointwise incidence
inequality whose average produces the exact `N₀/n²` coefficient. -/
theorem hmsosReconstructionWitness_physical_incidence {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) :
    2 * Fintype.card {z : HmsosPhysicalBaseSquares n //
      φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z true) s} ≤
    Fintype.card {x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) //
      φ ∈ hmsosReconstructionWitnessEvent β hR x s} := by
  let Z := {z : HmsosPhysicalBaseSquares n //
    φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z true) s}
  let X := {x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) //
    φ ∈ hmsosReconstructionWitnessEvent β hR x s}
  let f : Z × Bool → X := fun p =>
    ⟨hmsosPhysicalColumnTriangle φ p.1.1 p.2, by
      cases hb : p.2
      · exact (hmsosReconstructionWitnessEvent_column_colors φ β hR s p.1.1).mp p.1.2
      · exact p.1.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨z,b⟩ ⟨w,c⟩ he
    have hv : hmsosPhysicalColumnTriangle φ z.1 b =
        hmsosPhysicalColumnTriangle φ w.1 c := congrArg (fun x : X => x.1) he
    have hh : (z.1,b) = (w.1,c) := hmsosPhysicalColumnTriangle_injective φ hv
    have hz : z = w := Subtype.ext (congrArg Prod.fst hh)
    have hb : b = c := congrArg (fun p : HmsosPhysicalBaseSquares n × Bool => p.2) hh
    exact Prod.ext hz hb
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] using hc

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosReconstructionWitnessEvent_column_colors`

```lean
theorem hmsosReconstructionWitnessEvent_column_colors {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) (z : HmsosPhysicalBaseSquares n) :
    φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z true) s ↔
      φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z false) s
```

### `hmsosReconstructionWitness_physical_incidence`

```lean
theorem hmsosReconstructionWitness_physical_incidence {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) :
    2 * Fintype.card {z : HmsosPhysicalBaseSquares n //
      φ ∈ hmsosReconstructionWitnessEvent β hR (hmsosPhysicalColumnTriangle φ z true) s} ≤
    Fintype.card {x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) //
      φ ∈ hmsosReconstructionWitnessEvent β hR x s}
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
