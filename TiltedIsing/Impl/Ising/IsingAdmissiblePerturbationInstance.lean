-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPlanarLift

import Mathlib.Tactic

/-!
# The effective Ising interaction is an admissible contact perturbation

`prop:ising-admissible-perturbation` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): the labels of the
infinite-height closed-contour correction `U_{t,Γ}` are the ordered contour clusters with nonzero
Ursell coefficient, with carrier the closed edge-neighbourhood of their faces, mass the total
number of plaquettes and coefficient `-φᵀ/k!`. They satisfy every requirement of
`def:interface-perturbation` (Definition 3.27 [`def:interface-perturbation`]), uniformly on all matching cylinders and on the plane.

The only premise is the frozen input `RootedPolymerConvergenceInput`, which enters through
the anchored norm (`eq:ising-anchored-clusters`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-- **The effective Ising interaction as an admissible contact perturbation**
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]), conditional on
the input `RootedPolymerConvergenceInput`. -/
def isingEffectiveInterfacePerturbation (hP : RootedPolymerConvergenceInput) :
    InterfacePerturbation 19 where
  family := isingEffectiveInterfaceContactFamily
  sectorEquiv := Equiv.refl _
  auxiliaryPlaquetteEquiv := fun _ => Equiv.refl _
  auxiliaryGraph_matches := by
    intro s p q
    exact Iff.rfl
  normC := 38 * Real.exp 1
  normC_pos := by positivity
  normc := 3 / 4
  normc_pos := by norm_num
  threshold := 1400
  threshold_pos := by norm_num
  contactNorm := isingEffectiveInterfaceContactFamily_contactNorm hP
  translation := isingEffectiveInterfaceContactTranslation
  sameCylinder := fun s s' h => isingSameCylinderLabelEquiv s s' h
  sameCylinder_carrier := fun s s' h x p => isingSameCylinderLabel_carrier s s' h x p
  sameCylinder_mass := fun s s' h x => isingSameCylinderLabel_mass s s' h x
  sameCylinder_coefficient := fun s s' h x => isingSameCylinderLabel_coefficient s s' h x
  sameCylinder_shiftLabel := fun s s' h d x => isingSameCylinderLabel_shift s s' h d x
  labelLift := fun _ _ _ hn M N P hconn hM hN root _ =>
    isingLabelLiftEquiv hn M N P hconn hM hN root
  labelLift_carrier := fun _ _ _ hn M N P hconn hM hN root height x =>
    isingLabelLift_carrier hn M N P hconn hM hN root height x
  labelLift_mass := fun _ _ _ hn M N P hconn hM hN root _ x =>
    isingLabelLift_mass hn M N P hconn hM hN root x
  labelLift_coefficient := fun _ _ _ hn M N P hconn hM hN root _ x =>
    isingLabelLift_coefficient hn M N P hconn hM hN root x
  planarLabelLift := fun _ _ _ hn M P _ _ root _ htrivial =>
    isingPlanarLabelLift hn M P root htrivial
  planarLabelLift_carrier := fun _ _ _ hn M P _ _ root height htrivial x =>
    isingPlanarLabelLift_carrier hn M P root htrivial height x
  planarLabelLift_mass := fun _ _ _ hn M P _ _ root _ htrivial x =>
    isingPlanarLabelLift_mass hn M P root htrivial x
  planarLabelLift_coefficient := fun _ _ _ hn M P _ _ root _ htrivial x =>
    isingPlanarLabelLift_coefficient hn M P root htrivial x

/-- **Statement (Proposition 6.24 [`prop:ising-admissible-perturbation`], the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).**

```lean
theorem ising_admissible_perturbation (hP : RootedPolymerConvergenceInput) :
    ∃ U : InterfacePerturbation 19,
      U.family = isingEffectiveInterfaceContactFamily ∧
      U.normC = 38 * Real.exp 1 ∧ U.normc = 3 / 4 ∧ U.threshold = 1400 ∧
      Nonempty (U.family.Label none) ∧ ∀ S, Nonempty (U.family.Label (some S))
```

* "The infinite-height closed-contour correction `U_{t,Γ}` satisfies
  `def:interface-perturbation`" (Proposition 6.24 [`prop:ising-admissible-perturbation`]): `U : InterfacePerturbation 19` whose family is the
  ordered-cluster family `isingEffectiveInterfaceContactFamily` (labels = ordered contour clusters
  with nonzero `φᵀ`, carrier = closed edge-neighbourhoods, `m_X = Σ|γ_i|`, `b_X = -φᵀ/k!`,
  the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]; `C₀ = 19` from the closed-neighbourhood count, the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). The identification
  of its contact functional with `eq:ising-U-clusters` is
  `isingEffectiveInterfaceContactFamily_cluster_label_identification` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
* "uniformly on all matching cylinders" (Proposition 6.24 [`prop:ising-admissible-perturbation`]): the constants `normC = 38e`, `normc = 3/4`,
  `threshold = 1400` are numerals, independent of the sector; the planar family (Definition 3.27 [`def:interface-perturbation`]) is
  included.
* Every field of `def:interface-perturbation` is proved: anchored norm
  (`isingEffectiveInterfaceContactFamily_contactNorm`, the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]), translation covariance,
  same-cylinder identification, the label correspondence `labelLift` with carriers modulo `H_P`
  (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]) and the planar correspondence for `H_P = {0}` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
* The two nonemptiness conjuncts exclude vacuity of the label families.
* "Hence the normalized single-surface law and its Tetris image satisfy
  `thm:history-rg-input`" (Proposition 6.24 [`prop:ising-admissible-perturbation`]) is the application of Theorem 4.7 [`thm:history-rg-input`] to
  this `U`; it is not part of this declaration.

Premise: the input `RootedPolymerConvergenceInput` (FV18 Thm 5.4 / Rem. 5.5), used only for the
anchored norm, applied to finite contour families. -/
theorem ising_admissible_perturbation (hP : RootedPolymerConvergenceInput) :
    ∃ U : InterfacePerturbation 19,
      U.family = isingEffectiveInterfaceContactFamily ∧
      U.normC = 38 * Real.exp 1 ∧ U.normc = 3 / 4 ∧ U.threshold = 1400 ∧
      Nonempty (U.family.Label none) ∧ ∀ S, Nonempty (U.family.Label (some S)) :=
  ⟨isingEffectiveInterfacePerturbation hP, rfl, rfl, rfl, rfl,
    isingEffectiveInterfaceContactFamily_labels_nonempty.1,
    isingEffectiveInterfaceContactFamily_labels_nonempty.2⟩

end
end TiltedIsing.Impl.Ising

end
