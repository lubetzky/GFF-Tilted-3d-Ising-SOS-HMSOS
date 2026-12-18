-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # Charge conservation on the original signed contraction slots -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private def chargeSign (a : Fin 4) : ℤ :=
  (if a.val % 2 = 0 then 1 else 0) - (if a.val % 2 = 1 then 1 else 0)

private theorem sum_chargeSign_eq_sub {I : Type*} [DecidableEq I]
    (S : Finset I) (a : I → Fin 4) :
    (∑ i ∈ S, chargeSign (a i)) =
      ((S.filter fun i => (a i).val % 2 = 0).card : ℤ) -
        (S.filter fun i => (a i).val % 2 = 1).card := by
  simp [chargeSign, Finset.sum_sub_distrib, Finset.sum_ite]

private theorem sum_chargeSign_eq_zero_iff {n : ℕ} (a : Fin n → Fin 4) :
    (∑ i, chargeSign (a i)) = 0 ↔ InfraredBalancedLabels a := by
  classical
  rw [sum_chargeSign_eq_sub, sub_eq_zero, Nat.cast_inj]
  rfl

private theorem internal_chargeSign_eq_zero {s d : ℕ} (A : PlaneWickDatum s d)
    (a : PlaneSlot A.degree → Fin 4)
    (h : let black := fun b => (a b).val % 2 == 0
      ((planeInternalSlots A).filter (fun b => !black b)).length =
        ((planeInternalSlots A).filter black).length) :
    (∑ b ∈ (planeInternalSlots A).toFinset, chargeSign (a b)) = 0 := by
  classical
  let fast := planeInternalSlots A
  let black (b : PlaneSlot A.degree) := (a b).val % 2 == 0
  change (fast.filter (fun b => !black b)).length = (fast.filter black).length at h
  have hcard (f : PlaneSlot A.degree → Bool) :
      (fast.toFinset.filter fun b => f b).card = (fast.filter f).length := by
    have he : fast.toFinset.filter (fun b => f b) = (fast.filter f).toFinset := by
      ext b
      simp
    rw [he, List.toFinset_card_of_nodup ((planeInternalSlots_nodup A).filter f)]
  have hb (b : PlaneSlot A.degree) : (black b : Prop) ↔ (a b).val % 2 = 0 :=
    beq_iff_eq
  have hw (b : PlaneSlot A.degree) : (!black b : Prop) ↔ (a b).val % 2 = 1 := by
    by_cases h0 : (a b).val % 2 = 0
    · simp [black, h0]
    · have h1 : (a b).val % 2 = 1 := by omega
      simp [black, h1]
  have hb' : (fast.toFinset.filter fun b => (a b).val % 2 = 0) =
      fast.toFinset.filter (fun b => black b) := by
    ext b
    simp only [Finset.mem_filter, hb]
  have hw' : (fast.toFinset.filter fun b => (a b).val % 2 = 1) =
      fast.toFinset.filter (fun b => !black b) := by
    ext b
    simp only [Finset.mem_filter, hw]
  rw [sum_chargeSign_eq_sub, hb', hw', hcard, hcard, h, sub_self]

/-- Charge counts on the retained and fast slots add up to the charge
counts of the original ordered children. Equal fast counts therefore
leave a balanced retained word whenever the incoming children balance. -/
theorem printedPrepared_retainedBalanced_of_childBalance {s d : ℕ} (A : PlaneWickDatum s d)
    (a : PlaneSlot A.degree → Fin 4)
    (hchild : ∀ i, InfraredBalancedLabels (fun k => a ⟨i, k⟩))
    (hfast : let black := fun b => (a b).val % 2 == 0
      ((planeInternalSlots A).filter (fun b => !black b)).length =
        ((planeInternalSlots A).filter black).length) :
    InfraredBalancedLabels (a ∘ A.external) := by
  classical
  have htotal : (∑ b, chargeSign (a b)) = 0 := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun i _ => (sum_chargeSign_eq_zero_iff _).mpr (hchild i)
  have hsplit : (planeInternalSlots A).toFinset = Finset.univ \ Finset.univ.map A.external := by
    ext b
    simp [planeInternalSlots_mem]
  have hsum := Finset.sum_sdiff (f := fun b => chargeSign (a b))
    (Finset.subset_univ (Finset.univ.map A.external))
  rw [← hsplit, internal_chargeSign_eq_zero A a hfast, zero_add, htotal,
    Finset.sum_map] at hsum
  exact (sum_chargeSign_eq_zero_iff _).mp hsum

/-- On an unbalanced retained charge word, the actual signed forest
weight of balanced children vanishes before testing the exterior
fields. The cancellation uses the same original fast complement. -/
theorem printedPreparedChargeFastWeight_eq_zero_of_unbalanced_retention {s d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (j : ℕ) (z : ℂ)
    (a : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField)
    (hchild : ∀ i, InfraredBalancedLabels (fun k => a ⟨i, k⟩))
    (hout : ¬ InfraredBalancedLabels (a ∘ A.external)) :
    preparedParentChargeFastWeight A j z a F = 0 := by
  classical
  unfold preparedParentChargeFastWeight
  dsimp only
  split_ifs with he hfast
  · rfl
  · exact False.elim (hout (printedPrepared_retainedBalanced_of_childBalance A a hchild hfast))
  · rfl

end TiltedIsing.Impl.Reference.GMT17Printed
