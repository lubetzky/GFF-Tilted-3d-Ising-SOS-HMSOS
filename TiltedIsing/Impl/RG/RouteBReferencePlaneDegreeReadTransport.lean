-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneOccurrenceDegreeFibre
public import TiltedIsing.Impl.RG.RouteBReferenceDegreeExteriorSum
public import TiltedIsing.Impl.RG.RouteBReferenceWeightedGuardedWords
import all TiltedIsing.Impl.RG.RouteBReferencePlaneOccurrenceDegreeFibre
import all TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneFibre
import all TiltedIsing.Impl.RG.RouteBReferenceGroupedContractedShape
import all TiltedIsing.Impl.RG.RouteBReferenceFixedWordPick

/-! # Transport of the plane degree fibre to the ordered Item 5 source slots -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The inverse degree reindexing gives the same ordered occurrence as the
retained pick with its Item 5 source allocation. The equality keeps the
exterior word and the shape together. -/
theorem routeB_planeOccurrenceDegreeFibre_symm_retainedShape
    {m : ℕ} (k : RouteBContractedDegreeKey)
    (legs : ∀ v, Fin (k.2.val v+2) → SelectedPlaneLeg)
    (owner : Fin m → Fin (k.1+1))
    (K : NativePositionRetainedSubset (fun v => k.2.val v+2) (fun v l => (legs v l).1))
    (hK : k.1 = 0 → 0 < K.pairs) (p : Equiv.Perm (Fin K.degree)) :
    let keep := routeBItem5OrderedKeep owner
    let hord := routeBItem5OrderedKeep_strictMono owner
    let hp := fun v : Fin (k.1+1) => Nat.zero_lt_succ (k.2.val v+1)
    let cut := (finiteWindowRetainedPickFibreEquiv k.2.property hp legs K keep hord) p
    let pick := (routeBFixedWordContractedPickEquiv k.2.property K.degree_pos
      (fun v l => (legs v l).1)) ⟨⟨K,cut⟩, rfl, hK⟩
    ((routeB_planeOccurrenceDegreeFibreEquiv K.degree m k).symm
      ⟨legs, owner, pick⟩).val =
      ⟨_, finiteWindowRetainedShape k.2.property hp legs K keep hord p⟩ := by
  intro keep hord hp cut pick
  let S := finiteWindowRetainedShape k.2.property hp legs K keep hord p
  have hNotCarry : ¬ (k.1 = 0 ∧ K.pairs = 0) :=
    fun h => (Nat.ne_of_gt (hK h.1)) h.2
  have hk : routeB_planeOccurrenceDegreeKey S = some k := by
    change (if k.1 = 0 ∧ K.pairs = 0 then none else _) = _
    rw [ite_eq_right hNotCarry]
    congr 1
  let x : {x : Σ β : Fin K.degree → SelectedPlaneLeg, SelectedPlaneShape (m := m) β //
      routeB_planeOccurrenceDegreeKey x.2 = some k} := ⟨⟨_, S⟩, hk⟩
  have hx : routeB_planeOccurrenceDegreeFibreEquiv K.degree m k x = ⟨legs, owner, pick⟩ := by
    let G := routeB_groupedContractedShape_degreeFibreEquiv K.degree m k.1 k.2.val k.2.property
    change G ⟨⟨k.1, _, _, _, legs, (fun l => (keep l).1), _⟩, _⟩ = _
    apply G.symm.injective
    rw [G.symm_apply_apply]
    apply Subtype.ext
    change RouteBGroupedContractedShape.mk k.1 _ _ _ legs owner _ =
      RouteBGroupedContractedShape.mk k.1 _ _ _ legs owner pick
    apply congrArg (RouteBGroupedContractedShape.mk k.1 _ _ _ legs owner)
    apply congrArg (Sigma.mk K.pairs)
    apply Subtype.ext
    apply Equiv.ext
    intro l
    rcases l with l | l | l <;> rfl
  exact congrArg Subtype.val
    ((routeB_planeOccurrenceDegreeFibreEquiv K.degree m k).symm_apply_eq.mpr hx.symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
