-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingRouting
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondChildTranslationBound
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # The crossing line of an actual signed parent pairing -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Select an oriented crossing incidence in the actual connected
Pfaffian term and restrict its occurrence atlas to the chosen child.
This applies at any child index, including the original anchor. -/
theorem printedConnectedBranchPairing_route {s d : ℕ} (D : PlaneWickDatum (s + 2) d)
    (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree))
    (ht : t ∈ pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D))
    (hc : (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤) (r : Fin (s + 2)) :
    let E := Equiv.ofBijective _ (printedBranchPairingOccurrences_bijective D t ht)
    ∃ (cross : Fin t.2.length) (side : Fin 2),
      (E (.inl (cross, side))).1 = r ∧
      let Left := {e : Fin t.2.length // e ≠ cross ∧ (E (.inl (e, 0))).1 = r}
      let Right := {e : Fin t.2.length // e ≠ cross ∧ (E (.inl (e, 1))).1 = r}
      let Slow := {i : Fin (2 * (d + 1)) // (E (.inr i)).1 = r}
      ∃ F : (Left ⊕ (Right ⊕ Slow)) ≃
          {p : PlaneSlot D.degree // p.1 = r ∧ p ≠ E (.inl (cross, side))},
        (∀ e : Left, (F (.inl e)).val = E (.inl (e.val, 0))) ∧
        (∀ e : Right, (F (.inr (.inl e))).val = E (.inl (e.val, 1))) ∧
        (∀ i : Slow, (F (.inr (.inr i))).val = E (.inr i.val)) := by
  classical
  intro E
  have hcard : 1 < Fintype.card (Fin (s + 2)) := by simp
  let verticesNontrivial : Nontrivial (Fin (s + 2)) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨l, hl, hcross⟩ := pairingGraph_exists_crossing Sigma.fst t.2 hc r
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
  subst l
  rcases hcross with h | h
  · refine ⟨i, 0, h.1, ?_⟩
    exact printedBranchPairing_route_of_crossing E (fun b : PlaneSlot D.degree => b.1 = r) i 0 h.2
  · refine ⟨i, 1, h.1, ?_⟩
    exact printedBranchPairing_route_of_crossing E (fun b : PlaneSlot D.degree => b.1 = r) i 1 h.2

/-- If the distinguished crossing is stored with its fixed end first,
orienting the line out of the moving child changes its sign exactly once.
This sign is in addition to the coefficient of the original Pfaffian
term. -/
theorem printedBranchCrossing_covariance_oriented (J : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (a b : Leg) (side : Fin 2) :
    dressedLine J z a b =
      (if side = 0 then (1 : ℂ) else -1) *
        dressedLine J z (printedBranchPairingEnd (a, b) side)
          (printedBranchPairingEnd (a, b) side.rev) := by
  fin_cases side
  · change dressedLine J z a b = (if (0 : Fin 2) = 0 then 1 else -1) * dressedLine J z a b
    simp
  · change planeCovariance J z a b =
      (if (1 : Fin 2) = 0 then 1 else -1) * planeCovariance J z b a
    rw [ite_eq_right (by decide), neg_one_mul]
    exact planeCovariance_skew_of_norm_lt_one J hz a b

/-- Extract a distinguished covariance from the actual pairing product.
All other pair addresses retain their original orientation. The signed
Pfaffian coefficient can be multiplied back after this factorization. -/
theorem printedBranchCrossing_pairingProduct {α : Type*}
    (J : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (V : α → Leg)
    (pairs : List (α × α)) (cross : Fin pairs.length) (side : Fin 2) :
    let e := pairs.get cross
    let a := printedBranchPairingEnd e side
    let b := printedBranchPairingEnd e side.rev
    let C (e : α × α) := dressedLine J z (V e.1) (V e.2)
    (pairs.map C).prod =
      (if side = 0 then (1 : ℂ) else -1) *
        (dressedLine J z (V a) (V b) *
          ∏ i : {i : Fin pairs.length // i ≠ cross}, C (pairs.get i.val)) := by
  classical
  intro e a b C
  let f (i : Fin pairs.length) := C (pairs.get i)
  have h₁ : (pairs.map C).prod = ∏ i, f i := by
    change (pairs.map C).prod = ∏ i, (C ∘ pairs.get) i
    rw [← List.prod_ofFn, ← List.map_ofFn, List.ofFn_get]
  have h₂ : (∏ i ∈ ({cross}ᶜ : Finset (Fin pairs.length)), f i) =
      ∏ i : {i : Fin pairs.length // i ≠ cross}, f i.val :=
    Finset.prod_subtype _ (fun i => by simp) f
  have h₃ (s : Fin 2) :
      V (printedBranchPairingEnd e s) = printedBranchPairingEnd (V e.1, V e.2) s := by
    fin_cases s <;> rfl
  rw [h₁, Fintype.prod_eq_mul_prod_compl cross f, h₂]
  change dressedLine J z (V e.1) (V e.2) * _ = _
  rw [show dressedLine J z (V e.1) (V e.2) =
    (if side = 0 then (1 : ℂ) else -1) * dressedLine J z (V a) (V b) from by
      simpa only [a, b, h₃] using printedBranchCrossing_covariance_oriented J z hz (V e.1) (V e.2) side]
  rw [mul_assoc]

/-- The actual ordered retained waves of a point parent factor into a
translation modulation, a product on the chosen child, and a product on
the fixed siblings. A rejected colour assignment kills the product
before translation. -/
theorem printedBranchRetainedWaves_factor {s d : ℕ} (D : PlaneWickDatum s d)
    (r : Fin s) (v : PlaneSlot D.degree → Leg) (x : Position)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let Moving := {i : Fin (2 * (d + 1)) // (D.external i).1 = r}
    let Fixed := {i : Fin (2 * (d + 1)) // (D.external i).1 ≠ r}
    let C (i : Fin (2 * (d + 1))) := positionCharacter (-(k i)) (v (D.external i)).1
    (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (secondParentTranslateChild v r x (D.external i)))) =
      if ∀ i, (v (D.external i)).2 = c i then
        (positionCharacter (-(∑ i : Moving, k i.val)) x * ∏ i : Moving, C i.val) *
          ∏ i : Fixed, C i.val
      else 0 := by
  classical
  intro Moving Fixed C
  have hField (i : Fin (2 * (d + 1))) :
      fieldSymbol (c i) (k i) (planeFieldAt (secondParentTranslateChild v r x (D.external i))) =
        if (v (D.external i)).2 = c i then
          C i * (if (D.external i).1 = r then positionCharacter (-(k i)) x else 1)
        else 0 := by
    rw [fieldSymbol_point]
    have h0 : positionCharacter (-(k i)) (0 : Position) = 1 := by simp [positionCharacter]
    simp only [secondParentTranslateChild, preparedParent_positionCharacter_add_site, C]
    split_ifs <;> simp only [h0]
  by_cases hc : ∀ i, (v (D.external i)).2 = c i
  · rw [ite_eq_left hc]
    simp only [hField, hc, ite_true, Finset.prod_mul_distrib]
    let P (i : Fin (2 * (d + 1))) := (D.external i).1 = r
    have hC : (∏ i, C i) = (∏ i : Moving, C i.val) * ∏ i : Fixed, C i.val :=
      (Fintype.prod_subtype_mul_prod_subtype P C).symm
    have hMove :
        (∏ i, if (D.external i).1 = r then positionCharacter (-(k i)) x else 1) =
          ∏ i : Moving, positionCharacter (-(k i.val)) x := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (fun i => by simp) _
    have hChar : (∏ i : Moving, positionCharacter (-(k i.val)) x) =
        positionCharacter (-(∑ i : Moving, k i.val)) x := by
      have hProd (p : Moving → Momentum) :
          (∏ i, positionCharacter (p i) x) = positionCharacter (∑ i, p i) x := by
        classical
        induction (Finset.univ : Finset Moving) using Finset.induction_on with
        | empty => simp [positionCharacter]
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, positionCharacter_add_momentum, ih]
      rw [hProd (fun i : Moving => -(k i.val)), Finset.sum_neg_distrib]
    rw [hC, hMove, hChar]
    ac_rfl
  · obtain ⟨i, hi⟩ := not_forall.mp hc
    rw [ite_eq_right hc]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hField, ite_eq_right hi]

end TiltedIsing.Impl.Reference.GMT17Printed
