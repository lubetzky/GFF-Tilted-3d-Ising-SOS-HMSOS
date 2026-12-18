-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceInputData
public import TiltedIsing.Impl.Interface.HistoryContactCarrier
public import TiltedIsing.Impl.Interface.ContactTranslation

/-! # Transport on physical contact cylinders

The perturbation labels are attached to a period cylinder, independent of
the matching used to present it. This packages that identification for
any two Gamma-compatible physical matchings (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- The physical sector name used by the contact family for a matching. -/
def interfaceInputPhysicalSector {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) : U.family.Sector :=
  U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)

/-- Gamma-compatible presentations of a fixed physical matching cylinder
have the same period lattice. -/
theorem interfaceInputPhysicalSector_period_eq {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hN : N ∈ gammaCompatible n Θ₁ Θ₂) :
    (U.sectorEquiv (interfaceInputPhysicalSector U hn M)).periodLattice =
      (U.sectorEquiv (interfaceInputPhysicalSector U hn N)).periodLattice := by
  have hpM := interfacePhysicalSector_periodLattice hn M hM
  have hpN := interfacePhysicalSector_periodLattice hn N hN
  simpa only [interfaceInputPhysicalSector, Equiv.apply_symm_apply] using hpM.trans hpN.symm

/-- Labels on the physical contact worlds of two compatible matchings are
identified through their common quotient cylinder. -/
noncomputable def interfaceInputPhysicalCylinderLabelEquiv {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hN : N ∈ gammaCompatible n Θ₁ Θ₂) :
    U.family.Label (interfacePhysicalContactWorld U hn M) ≃
      U.family.Label (interfacePhysicalContactWorld U hn N) := by
  let sM := interfaceInputPhysicalSector U hn M
  let sN := interfaceInputPhysicalSector U hn N
  exact U.sameCylinder sM sN (interfaceInputPhysicalSector_period_eq U hn M N hM hN)

/-- The physical label transport preserves the actual contact carrier,
mass, coefficient and cube-translation action. -/
theorem interfaceInputPhysicalCylinderLabelEquiv_data {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hN : N ∈ gammaCompatible n Θ₁ Θ₂)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    (∀ p : U.family.Plaquette (interfacePhysicalContactWorld U hn N),
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn N)
          (interfaceInputPhysicalCylinderLabelEquiv U hn M N hM hN x) ↔
        ∃ q ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x,
          p = interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
            U.auxiliaryPlaquetteEquiv (interfaceInputPhysicalSector U hn M)
            (interfaceInputPhysicalSector U hn N)
            (interfaceInputPhysicalSector_period_eq U hn M N hM hN) q) ∧
    U.family.mass (interfacePhysicalContactWorld U hn N)
        (interfaceInputPhysicalCylinderLabelEquiv U hn M N hM hN x) =
      U.family.mass (interfacePhysicalContactWorld U hn M) x ∧
    U.family.coefficient (interfacePhysicalContactWorld U hn N)
        (interfaceInputPhysicalCylinderLabelEquiv U hn M N hM hN x) =
      U.family.coefficient (interfacePhysicalContactWorld U hn M) x ∧
    (∀ d : Cube,
      interfaceInputPhysicalCylinderLabelEquiv U hn M N hM hN
        (U.translation.shiftLabel (interfacePhysicalContactWorld U hn M) d x) =
      U.translation.shiftLabel (interfacePhysicalContactWorld U hn N) d
        (interfaceInputPhysicalCylinderLabelEquiv U hn M N hM hN x)) := by
  let sM := interfaceInputPhysicalSector U hn M
  let sN := interfaceInputPhysicalSector U hn N
  exact interfaceInputSameCylinderLabels_data U sM sN
    (interfaceInputPhysicalSector_period_eq U hn M N hM hN) x

end TiltedIsing.Impl.Interface
end

/-!
## `interfaceInputPhysicalCylinderLabelEquiv_data`

The two matching sectors have the exact same period lattice by
`interfacePhysicalSector_periodLattice`. The displayed conjunctions retain
the clauses: plaquette carrier correspondence, label mass, coefficient,
and commutation with translation of labels by every source cube. Its axiom
list is printed above and contains only standard Lean axioms.
-/
