-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneReceiver
public import TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneFibre
import all TiltedIsing.Impl.RG.RouteBReferenceGroupedContractedShape

/-! # Reindexing the contracted plane receiver by child degree -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem occurrenceDegreeKey_eq_some_iff {f m : ℕ}
    (x : Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) β)
    (k : RouteBContractedDegreeKey)
    (hx : x.2.r = 0 → 0 < x.2.q) :
    routeB_planeOccurrenceDegreeKey x.2 = some k ↔
      (⟨x.2.r, x.2.fields⟩ : Σ r : ℕ, Fin (r+1) → ℕ) =
        ⟨k.1, fun v => k.2.val v + 2⟩ := by
  have hn : ¬ (x.2.r = 0 ∧ x.2.q = 0) := fun h => (Nat.ne_of_gt (hx h.1)) h.2
  have hmin (v : Fin (x.2.r+1)) : 2 ≤ x.2.fields v := by
    have hp := x.2.fields_positive v
    obtain ⟨t, ht⟩ := x.2.fields_even v
    omega
  rcases k with ⟨r,d,hd⟩
  unfold routeB_planeOccurrenceDegreeKey
  rw [if_neg hn, Option.some.injEq]
  constructor
  · intro h
    have hr : x.2.r = r := congrArg Sigma.fst h
    subst r
    have hdeg := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    refine congrArg (Sigma.mk x.2.r) (funext fun v => ?_)
    exact (Nat.sub_add_cancel (hmin v)).symm.trans
      (congrArg (fun n : ℕ => n + 2) (congrFun hdeg v))
  · intro h
    have hr : x.2.r = r := congrArg Sigma.fst h
    subst r
    have hdeg := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    apply congrArg (Sigma.mk x.2.r)
    apply Subtype.ext
    funext v
    change x.2.fields v - 2 = d v
    rw [congrFun hdeg v, Nat.add_sub_cancel]

/-- Each noncarry degree fibre of the receiver is indexed by the ordered child
words, the source owners and the sorted contracted picks of those degrees. -/
noncomputable def routeB_planeOccurrenceDegreeFibreEquiv
    (f m : ℕ) (k : RouteBContractedDegreeKey) :
    {x : Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) β //
      routeB_planeOccurrenceDegreeKey x.2 = some k} ≃
      Σ legs : (∀ v, Fin (k.2.val v+2) → SelectedPlaneLeg),
        (Fin m → Fin (k.1+1)) ×
          RouteBFixedWordContractedPick (fun v => k.2.val v+2)
            (fun v l => (legs v l).1) f := by
  let E : {x : Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) β //
      routeB_planeOccurrenceDegreeKey x.2 = some k} ≃
      {x : ContractedShape f m // routeB_planeOccurrenceDegreeKey x.val.2 = some k} :=
    ⟨fun x => ⟨⟨x.val, fun hr => by
        by_contra! hq
        have hz : x.val.2.q = 0 := by omega
        have he := x.property
        simp [routeB_planeOccurrenceDegreeKey, hr, hz] at he⟩, x.property⟩,
      fun x => ⟨x.val.val, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let G := (routeBGroupedContractedShapeEquiv f m).subtypeEquiv
    (p := fun x => routeB_planeOccurrenceDegreeKey x.val.2 = some k)
    (q := fun x => (⟨x.r,x.fields⟩ : Σ r : ℕ, Fin (r+1) → ℕ) =
      ⟨k.1, fun v => k.2.val v + 2⟩)
    (fun x => occurrenceDegreeKey_eq_some_iff x.val k x.property)
  exact E.trans (G.trans (routeB_groupedContractedShape_degreeFibreEquiv f m k.1 k.2.val k.2.property))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
