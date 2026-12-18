-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessPairing

/-! # Physical squares and the two reference triangles above them

Physical base squares in one period cell have distinct
horizontal reference faces modulo the physical period lattice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The `n²` physical base squares in one period cell. -/
abbrev HmsosPhysicalBaseSquares (n : ℕ+) := Fin (n : ℕ) × Fin (n : ℕ)

/-- Use the original integer coordinates of a base square. -/
def hmsosPhysicalBaseSquare {n : ℕ+} (z : HmsosPhysicalBaseSquares n) : Square :=
  (z.1.val,z.2.val)

/-- The two triangles of the horizontal reference lozenge have one
common diagonal coordinate and opposite colors. -/
def hmsosPhysicalColumnTriangle {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : HmsosPhysicalBaseSquares n) (b : Bool) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  ((hmsosPhysicalColumnReferenceTriangle φ (hmsosPhysicalBaseSquare z)).1,b)

/-- Every horizontal reference face has orientation `2` in the projected
tile carrier. -/
theorem hmsosPhysicalColumnReferencePlaquette_orientation {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) :
    (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ z))).2 = 2 := by
  change edgeOrientation
    (plaquetteEdge (z.1,z.2,TiltedIsing.columnHeight φ.spin z-1) 2).1
    (plaquetteEdge (z.1,z.2,TiltedIsing.columnHeight φ.spin z-1) 2).2 = 2
  exact plaquetteEdge_orientation _ _

/-- Both colors above different physical base squares are different
quotient triangles. This uses the exact physical-period face equivalence,
not a planar-lift assumption. -/
theorem hmsosPhysicalColumnTriangle_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Function.Injective (fun p : HmsosPhysicalBaseSquares n × Bool =>
      hmsosPhysicalColumnTriangle φ p.1 p.2) := by
  rintro ⟨z,b⟩ ⟨w,c⟩ he
  have hcoord := congrArg Prod.fst he
  have hcolor : b = c := congrArg Prod.snd he
  have htri : hmsosPhysicalColumnReferenceTriangle φ (hmsosPhysicalBaseSquare z) =
      hmsosPhysicalColumnReferenceTriangle φ (hmsosPhysicalBaseSquare w) := by
    apply Prod.ext
    · exact hcoord
    · rfl
  have htile : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ (hmsosPhysicalBaseSquare z))) =
      projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ (hmsosPhysicalBaseSquare w))) :=
    Prod.ext htri ((hmsosPhysicalColumnReferencePlaquette_orientation φ _).trans
      (hmsosPhysicalColumnReferencePlaquette_orientation φ _).symm)
  obtain ⟨γ,⟨p,rfl⟩,hpos,-⟩ :=
    (φ.projectFace_eq_iff _ _).mp htile
  have hx := congrArg (fun q : Cube => q.1) hpos
  have hy := congrArg (fun q : Cube => q.2.1) hpos
  change (z.1.val : ℤ) = (w.1.val : ℤ) + p.1 * (n : ℕ) at hx
  change (z.2.val : ℤ) = (w.2.val : ℤ) + p.2 * (n : ℕ) at hy
  have hmod (i j : Fin (n : ℕ)) (k : ℤ)
      (h : (i.val : ℤ) = (j.val : ℤ) + k*(n : ℕ)) : i = j := by
    have hi : (i.val : ℤ) < (n : ℕ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (n : ℕ) := by exact_mod_cast j.isLt
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have hi0 : (0 : ℤ) ≤ i.val := Int.natCast_nonneg _
    have hj0 : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
    have hk : k = 0 := by
      by_contra hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · have hp := mul_nonneg (show (0 : ℤ) ≤ -k-1 by omega) hn.le
        nlinarith
      · have hp := mul_nonneg (show (0 : ℤ) ≤ k-1 by omega) hn.le
        nlinarith
    apply Fin.ext
    exact_mod_cast (by simpa only [hk,zero_mul,add_zero] using h : (i.val : ℤ) = j.val)
  exact Prod.ext (Prod.ext (hmod _ _ _ hx) (hmod _ _ _ hy)) hcolor

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosPhysicalColumnReferencePlaquette_orientation`

```lean
theorem hmsosPhysicalColumnReferencePlaquette_orientation {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) :
    (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ z))).2 = 2
```

### `hmsosPhysicalColumnTriangle_injective`

```lean
theorem hmsosPhysicalColumnTriangle_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Function.Injective (fun p : HmsosPhysicalBaseSquares n × Bool =>
      hmsosPhysicalColumnTriangle φ p.1 p.2)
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
