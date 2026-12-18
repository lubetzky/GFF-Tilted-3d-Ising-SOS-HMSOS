-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # Inactive sorting stages contribute no defect objects -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- A separated family of nonempty defects whose patch is its reference is empty. -/
theorem cylDefectFamily_empty_of_patch_eq {Λ : Type} [AddCommGroup Λ]
    {P : Λ →+ Cube} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hpatch : combineCylAxisDefectFamily P i φ F hF = φ) :
    F = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨q, hq⟩ := hnonempty d hd
  obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective q
  have hs : p ∈ cylAxisSupportLift P i d.support := by
    change QuotientAddGroup.mk p ∈ d.support
    rwa [hp]
  rw [← d.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hs
  obtain ⟨b, hb, rfl⟩ := hs
  have hmem : axisPlanePoint i b ∈ cylAxisSupportLift P i d.support := by
    change QuotientAddGroup.mk (axisPlanePoint i b) ∈ d.support
    rwa [hp]
  have he := combineCylAxisDefectFamily_eq_on_support F hF d hd b hmem
  rw [hpatch] at he
  exact hb he.symm

/-- The first and second identity steps of an actual auxiliary history have empty defect
families (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryHistory_inactiveDefects {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → X.history.lower.outerDefects = ∅) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → X.history.lower.innerDefects = ∅) := by
  constructor
  · intro h
    exact cylDefectFamily_empty_of_patch_eq _ X.history.lower.outerSeparated
      X.history.lower.outerSupportsNonempty
      (X.history.lower.intermediateIsPatch.symm.trans (X.outerStep.1 h))
  · intro h
    exact cylDefectFamily_empty_of_patch_eq _ X.history.lower.innerSeparated
      X.history.lower.innerSupportsNonempty
      (X.history.lower.finalIsPatch.symm.trans (X.innerStep.1 h))

end TiltedIsing.Impl.Interface

/-!
## `auxiliaryHistory_inactiveDefects`

```lean
theorem auxiliaryHistory_inactiveDefects {S: InterfaceMatchingSector}
 (X: AuxiliaryInterfaceHistory S):
 (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → X.history.lower.outerDefects = ∅) ∧
 (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → X.history.lower.innerDefects = ∅)
```

* Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. `S` is arbitrary and `X` is an actual auxiliary history.
* The two orientation-count equalities select the inactive outer and inner steps.
 The corresponding identity field of `X` forces its defect family to be empty.
 The vertical inactivity condition is already a field of the history.
-/
