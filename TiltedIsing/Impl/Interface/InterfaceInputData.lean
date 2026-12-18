-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ImageWeight
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent
public import TiltedIsing.Impl.Tetris.DotArrow

/-! # Shared source carriers for the Interface RG input

The image weight and cylinder label data used by the input proof are
packaged here without choosing a matching-dependent label family. The
source is Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; identifies labels
through the matching cylinder itself.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical

/-- The auxiliary cylinder sector associated with an actual torus matching.
This is the sector used by the perturbation family, not a fresh matching
indexed label carrier. -/
noncomputable def interfaceInputSector {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : U.family.Sector :=
  U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)

/-- The source's label identification across two presentations of one
auxiliary cylinder. -/
noncomputable def interfaceInputSameCylinderLabels {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice) :
    U.family.Label (some s) ≃ U.family.Label (some s') :=
  U.sameCylinder s s' h

/-- A common-cylinder relabelling preserves the marked carrier, mass,
coefficient and diagonal shift action. These are the data consumed by
the Interface canonical coefficient construction. -/
theorem interfaceInputSameCylinderLabels_data {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (x : U.family.Label (some s)) :
    (∀ p : U.family.Plaquette (some s'),
      p ∈ U.family.carrier (some s') (interfaceInputSameCylinderLabels U s s' h x) ↔
        ∃ q ∈ U.family.carrier (some s) x,
          p = interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
            U.auxiliaryPlaquetteEquiv s s' h q) ∧
    U.family.mass (some s') (interfaceInputSameCylinderLabels U s s' h x) =
      U.family.mass (some s) x ∧
    U.family.coefficient (some s') (interfaceInputSameCylinderLabels U s s' h x) =
      U.family.coefficient (some s) x ∧
    (∀ d : Cube,
      interfaceInputSameCylinderLabels U s s' h (U.translation.shiftLabel (some s) d x) =
        U.translation.shiftLabel (some s') d
          (interfaceInputSameCylinderLabels U s s' h x)) := by
  refine ⟨?_, U.sameCylinder_mass s s' h x, U.sameCylinder_coefficient s s' h x, ?_⟩
  · intro p
    exact U.sameCylinder_carrier s s' h x p
  · intro d
    exact U.sameCylinder_shiftLabel s s' h d x

/-- The actual three-step image weight on a prescribed Gamma sector,
using the complete bubble-free interface carrier and the cylinder-indexed
contact functional. This is the source object of `eq:interface-image-weight`.
-/
noncomputable def interfaceInputImageWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ENNReal :=
  interfaceImageWeight U t hn φ hφ

/-- The unbounded source carrier and its cylinder sum are exactly the
three-stage fiber, including its separate existential slab witnesses. -/
theorem interfaceInputImageWeight_eq_threeStageFiber {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    interfaceInputImageWeight U t hn φ hφ =
      ∑' I : InterfaceMatchingFiber φ,
        ENNReal.ofReal (Real.exp
          (-t * ((TiltedIsing.isingEnergy n I.val.val : ℝ) - torusArea n Θ₁ Θ₂) +
            (interfaceContactFunctional U.family t
              (interfacePhysicalContactWorld U hn φ)).U
                (interfacePhysicalContactFaces U hn φ hφ I.val.periodicSurface))) := by
  exact interfaceImageWeight_eq U t hn φ hφ

/-- Named, compiled positive-budget input for Interface input helpers.
It retains exactly the parent statement proved by the Interface budget
provider. -/
abbrev InterfaceInputPositiveBudgetStatement : Prop := InterfacePositiveBudgetPropStatement

end TiltedIsing.Impl.Interface
end

/-!
## Statements

### `interfaceInputSameCylinderLabels_data`

```lean
theorem interfaceInputSameCylinderLabels_data {C₀ : ℕ}
 (U: InterfacePerturbation C₀) (s s' : U.family.Sector)
 (h: (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
 (x: U.family.Label (some s)):
 (∀ p: U.family.Plaquette (some s'),
 p ∈ U.family.carrier (some s') (interfaceInputSameCylinderLabels U s s' h x) ↔
 ∃ q ∈ U.family.carrier (some s) x,
 p = interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
 U.auxiliaryPlaquetteEquiv s s' h q) ∧
 U.family.mass (some s') (interfaceInputSameCylinderLabels U s s' h x) =
 U.family.mass (some s) x ∧
 U.family.coefficient (some s') (interfaceInputSameCylinderLabels U s s' h x) =
 U.family.coefficient (some s) x ∧
 (∀ d: Cube,
 interfaceInputSameCylinderLabels U s s' h (U.translation.shiftLabel (some s) d x) =
 U.translation.shiftLabel (some s') d
 (interfaceInputSameCylinderLabels U s s' h x))
```

* Source setup: `U` is the admissible perturbation and `s,s'` present one cylinder.
* Source identification: `h` is the equality of the matching period lattices.
* Source conclusion: carrier, mass, coefficient and shift compatibility are the four clauses,
 inherited from the same-cylinder equivalence.

### `interfaceInputImageWeight_eq_threeStageFiber`

```lean
theorem interfaceInputImageWeight_eq_threeStageFiber {C₀ : ℕ}
 (U: InterfacePerturbation C₀) (t: ℝ) {n Θ₁ Θ₂ : ℕ+}
 (hn: 3 ≤ (n: ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
 (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂):
 interfaceInputImageWeight U t hn φ hφ =
 ∑' I: InterfaceMatchingFiber φ,
 ENNReal.ofReal (Real.exp
 (-t * ((TiltedIsing.isingEnergy n I.val.val: ℝ) - torusArea n Θ₁ Θ₂) +
 (interfaceContactFunctional U.family t
 (interfacePhysicalContactWorld U hn φ)).U
 (interfacePhysicalContactFaces U hn φ hφ I.val.periodicSurface)))
```

* Temperature and physical period threshold are `t` and `hn`.
* `φ,hφ` range over the prescribed Gamma sector.
* The right side sums once over actual bubble-free interfaces in the three-step fiber.

-/
