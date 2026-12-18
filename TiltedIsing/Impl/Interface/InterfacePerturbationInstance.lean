-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation

/-!
# The unperturbed contact perturbation

The empty contact family is an admissible perturbation, as specified at
Definition 3.27 [`def:interface-perturbation`]. This supplies an inhabitant of the
`InterfacePerturbation` structure; the source identifies the unperturbed model as the empty label
family with `U = 0` at §3.3.5 [`sec:interface-perturbations`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge

/-- The empty label family over the full lattice and every auxiliary cylinder. -/
def emptyInterfaceContactFamily : InterfaceContactFamily 1 where
  Sector := InterfaceMatchingSector
  Plaquette := fun w =>
    match w with
    | none => Bond
    | some s => InterfaceCylinderPlaquette s
  Label := fun _ => PEmpty
  countableLabel := by
    intro w
    infer_instance
  graph := fun w =>
    match w with
    | none => interfacePlaquetteGraph
    | some s => interfaceCylinderPlaquetteGraph s
  planarPlaquetteEquiv := Equiv.refl _
  planarGraph_matches := by
    intro p q
    rfl
  carrier := by
    intro w x
    exact PEmpty.elim x
  mass := by
    intro w x
    exact PEmpty.elim x
  coefficient := by
    intro w x
    exact PEmpty.elim x
  mass_pos := by
    intro w x
    exact PEmpty.elim x
  carrier_nonempty := by
    intro w x
    exact PEmpty.elim x
  carrier_connected := by
    intro w x
    exact PEmpty.elim x
  carrier_size_le := by
    intro w x
    exact PEmpty.elim x

/-- The empty contact family with zero energy is an admissible perturbation. -/
def emptyInterfacePerturbation : InterfacePerturbation 1 where
  family := emptyInterfaceContactFamily
  sectorEquiv := Equiv.refl _
  auxiliaryPlaquetteEquiv := fun s => Equiv.refl _
  auxiliaryGraph_matches := by
    intro s p q
    rfl
  normC := 1
  normC_pos := zero_lt_one
  normc := 1
  normc_pos := zero_lt_one
  threshold := 1
  threshold_pos := zero_lt_one
  contactNorm := by
    intro t ht w p
    simp [anchoredContactLoad, emptyInterfaceContactFamily]
  translation :=
    { shiftLabel := fun _ _ x => PEmpty.elim x
      shiftLabel_zero := by
        intro w x
        exact PEmpty.elim x
      shiftLabel_add := by
        intro w d e x
        exact PEmpty.elim x
      carrier_shift := by
        intro w d x p
        exact PEmpty.elim x
      mass_shift := by
        intro w d x
        exact PEmpty.elim x
      coefficient_shift := by
        intro w d x
        exact PEmpty.elim x }
  sameCylinder := by
    intro s s' h
    exact Equiv.refl _
  sameCylinder_carrier := by
    intro s s' h x p
    exact PEmpty.elim x
  sameCylinder_mass := by
    intro s s' h x
    exact PEmpty.elim x
  sameCylinder_coefficient := by
    intro s s' h x
    exact PEmpty.elim x
  sameCylinder_shiftLabel := by
    intro s s' h d x
    exact PEmpty.elim x
  labelLift := by
    intro n Θ₁ Θ₂ hn M N P hconn hM hN root height
    refine
      { toFun := fun x => PEmpty.elim x.1
        invFun := fun x => PEmpty.elim x.1
        left_inv := ?_
        right_inv := ?_ }
    · intro x
      exact PEmpty.elim x.1
    · intro x
      exact PEmpty.elim x.1
  labelLift_carrier := by
    intro n Θ₁ Θ₂ hn M N P hconn hM hN root height x
    exact PEmpty.elim x.1
  labelLift_mass := by
    intro n Θ₁ Θ₂ hn M N P hconn hM hN root height x
    exact PEmpty.elim x.1
  labelLift_coefficient := by
    intro n Θ₁ Θ₂ hn M N P hconn hM hN root height x
    exact PEmpty.elim x.1
  planarLabelLift := by
    intro n Θ₁ Θ₂ hn M P hconn hM root height htrivial
    refine
      { toFun := fun x => PEmpty.elim x.1
        invFun := fun x => PEmpty.elim x.1
        left_inv := ?_
        right_inv := ?_ }
    · intro x
      exact PEmpty.elim x.1
    · intro x
      exact PEmpty.elim x.1
  planarLabelLift_carrier := by
    intro n Θ₁ Θ₂ hn M P hconn hM root height htrivial x
    exact PEmpty.elim x.1
  planarLabelLift_mass := by
    intro n Θ₁ Θ₂ hn M P hconn hM root height htrivial x
    exact PEmpty.elim x.1
  planarLabelLift_coefficient := by
    intro n Θ₁ Θ₂ hn M P hconn hM root height htrivial x
    exact PEmpty.elim x.1

/-- A concrete inhabitant of the admissible perturbation structure. -/
theorem emptyInterfacePerturbation_nonempty : Nonempty (InterfacePerturbation 1) :=
  ⟨emptyInterfacePerturbation⟩

end TiltedIsing.Impl.Interface

end
