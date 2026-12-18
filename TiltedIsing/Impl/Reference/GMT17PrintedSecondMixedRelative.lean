-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import Mathlib.Tactic

/-! # Mixed quadratic cancellation in relative parent coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The complete ordered parent symbol with the phase at every
current field position. Any coefficients kept at the original child
anchors can be restored by a factor independent of the translations. -/
noncomputable def secondPhasedParentSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (v : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  (∏ i, ∏ j : Fin (2 * (degree i + 1)),
    fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1) *
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) e c k

/-- The phased parent test only depends on its complete ordered rooted
datum, for any choice of translation anchor. -/
theorem secondPhasedParentTest_eq_of_rooted {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (v V : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (q : Probe 2 (2 * (d + 1))) (h : parentRootedLegs v e = parentRootedLegs V e) :
    torusPairing q (secondPhasedParentSymbol z v e q.color) =
      torusPairing q (secondPhasedParentSymbol z V e q.color) := by
  unfold torusPairing
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  have hW : secondParentWickIndex v e = secondParentWickIndex V e := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact Subtype.ext (congrArg (fun t => planeTopContourOutput (t, e)) h)
    · exact congrArg (fun t => planeTopContourWick (t, e)) h
  have hv := secondParentWickIndex_symbol_of_one v e z q.color p
  have hV := secondParentWickIndex_symbol_of_one V e z q.color p
  dsimp only at hv hV
  rw [hW, ← hV] at hv
  rw [mul_assoc, mul_assoc] at hv
  have hn : ((s + 1).factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
  exact congrArg (fun b => b * ∏ i, (q.packet i).density (torusConservingMomenta q.color p i))
    (mul_left_cancel₀ hn hv)

private def secondPinnedPositions {s : ℕ} (p : Fin (s + 1)) :
    {x : Fin (s + 1) → Position // x p = 0} ≃ ({i : Fin (s + 1) // i ≠ p} → Position) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if h : i = p then 0 else y ⟨i, h⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i = p
    · subst i
      simpa using x.property.symm
    · exact dite_eq_right hi
  right_inv y := by
    funext i
    exact dite_eq_right i.property

private def secondPinnedAtZero (s : ℕ) :
    (Fin s → Position) ≃ {x : Fin (s + 1) → Position // x 0 = 0} where
  toFun t := ⟨Fin.cases 0 t, rfl⟩
  invFun x := fun i => x.val i.succ
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact x.property.symm

private theorem torusPairing_const_mul {d : ℕ} (q : Probe 2 (2 * (d + 1))) (A : ℂ)
    (F : (Fin (2 * (d + 1)) → Momentum) → ℂ) :
    torusPairing q (fun k => A * F k) = A * torusPairing q F := by
  simp only [torusPairing, mul_assoc, MeasureTheory.integral_const_mul]
  ring

private theorem secondMixedChild_phased_slice_hasSum_zero {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r : Fin (s + 1)) (hr : degree r = 0)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (U : PlaneSlot degree → Leg)
    (hcolor : (U ⟨r, Fin.cast (by rw [hr]) (0 : Fin 2)⟩).2 ≠
      (U ⟨r, Fin.cast (by rw [hr]) (1 : Fin 2)⟩).2)
    (other : Fin (s + 1) → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe 2 (2 * (d + 1))) (A : ℂ) :
    HasSum (fun y : Position =>
      A * torusPairing q (secondPhasedParentSymbol z
        (fun b => ((U b).1 + Function.update other r y b.1, (U b).2)) e q.color)) 0 := by
  classical
  let V (y : Position) (b : PlaneSlot degree) :=
    ((U b).1 + Function.update other r y b.1, (U b).2)
  let u (i : Fin 2) := U ⟨r, Fin.cast (by rw [hr]) i⟩
  let v (b : PlaneSlot degree) := ((U b).1 + other b.1, (U b).2)
  have hv (y : Position) : V y = secondParentMoveMixedChild r hr u v y := by
    funext b
    obtain ⟨i, j⟩ := b
    by_cases hi : i = r
    · subst i
      simp [V, secondParentMoveMixedChild, secondMixedChildPlacedLeg, u, add_comm]
    · simp [V, secondParentMoveMixedChild, v, hi]
  let Φ : ℂ := (∏ i : Fin (s + 1), ∏ j : Fin (2 * (degree i + 1)),
    fermiPhase (U ⟨i, j⟩).2 (U ⟨i, j⟩).1) *
      ∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j : Fin (2 * (degree i + 1)),
        fermiPhase (U ⟨i, j⟩).2 (other i)
  have hphase (y : Position) :
      (∏ i : Fin (s + 1), ∏ j : Fin (2 * (degree i + 1)),
        fermiPhase (V y ⟨i, j⟩).2 (V y ⟨i, j⟩).1) =
        Φ * (fermiPhase (u 0).2 y * fermiPhase (u 1).2 y) := by
    simp only [V, fermiPhase_add, Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_mul_prod_compl r (fun i => ∏ j : Fin (2 * (degree i + 1)),
      fermiPhase (U ⟨i, j⟩).2 (Function.update other r y i))]
    simp only [Function.update_self]
    have hrest :
        (∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j : Fin (2 * (degree i + 1)),
          fermiPhase (U ⟨i, j⟩).2 (Function.update other r y i)) =
          ∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j : Fin (2 * (degree i + 1)),
            fermiPhase (U ⟨i, j⟩).2 (other i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by simpa using hi)]
    have he : (∏ j : Fin (2 * (degree r + 1)), fermiPhase (U ⟨r, j⟩).2 y) =
        fermiPhase (u 0).2 y * fermiPhase (u 1).2 y := by
      let f (j : Fin 2) := fermiPhase (u j).2 y
      change _ = f 0 * f 1
      rw [← Fin.prod_univ_two f]
      exact (Fintype.prod_equiv (finCongr (by rw [hr])) f
        (fun j : Fin (2 * (degree r + 1)) => fermiPhase (U ⟨r, j⟩).2 y)
        (fun _ => rfl)).symm
    rw [he, hrest]
    simp only [Φ]
    ring
  have H := (secondMixedChild_parentOrderedTest_hasSum_zero r hr z hD hZ hz
    u v hcolor e q).mul_left (A * Φ)
  rw [mul_zero] at H
  refine H.congr_fun fun y => ?_
  let G := parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (V y b)) e q.color
  have hl : secondPhasedParentSymbol z (V y) e q.color = fun k =>
      (Φ * (fermiPhase (u 0).2 y * fermiPhase (u 1).2 y)) * G k := by
    funext k
    exact congrArg (· * G k) (hphase y)
  change A * torusPairing q (secondPhasedParentSymbol z (V y) e q.color) =
    (A * Φ) * torusPairing q (fun k => (fermiPhase (u 0).2 y * fermiPhase (u 1).2 y) *
      parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v y b)) e q.color k)
  rw [← hv y, hl]
  change _ = (A * Φ) * torusPairing q (fun k => (fermiPhase (u 0).2 y * fermiPhase (u 1).2 y) * G k)
  let P := fermiPhase (u 0).2 y * fermiPhase (u 1).2 y
  calc
    _ = A * ((Φ * P) * torusPairing q G) :=
      congrArg (A * ·) (torusPairing_const_mul q (Φ * P) G)
    _ = (A * Φ) * (P * torusPairing q G) := by ring
    _ = _ := congrArg ((A * Φ) * ·) (torusPairing_const_mul q P G).symm

private theorem hasSum_zero_of_product_slices {α β : Type*} {G : α × β → ℂ}
    (hG : Summable G) (hslice : ∀ b, HasSum (fun a => G (a, b)) 0) : HasSum G 0 := by
  let E := Equiv.prodComm β α
  let F := G ∘ E
  have hf : Summable F := E.summable_iff.mpr hG
  have ht : (∑' x, F x) = 0 := by
    rw [hf.tsum_prod' (fun b => (hslice b).summable)]
    exact (tsum_congr fun b => (hslice b).tsum_eq).trans tsum_zero
  exact E.hasSum_iff.mp (ht ▸ hf.hasSum)

/-- Sum the ordered mixed quadratic child in a relative parent, including
when that child is initially pinned. The summability hypothesis is on
the signed parent test over the relative placements. -/
theorem secondMixedChild_relativeTest_hasSum_zero_of_summable {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r p : Fin (s + 1)) (hr : degree r = 0) (hp : r ≠ p)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (U : PlaneSlot degree → Leg)
    (hcolor : (U ⟨r, Fin.cast (by rw [hr]) (0 : Fin 2)⟩).2 ≠
      (U ⟨r, Fin.cast (by rw [hr]) (1 : Fin 2)⟩).2)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe 2 (2 * (d + 1))) (A : ℂ)
    (hs : Summable (fun x : Fin s → Position =>
      A * torusPairing q (secondPhasedParentSymbol z (secondParentPlacedLegs U x) e q.color))) :
    HasSum (fun x : Fin s → Position =>
      A * torusPairing q (secondPhasedParentSymbol z (secondParentPlacedLegs U x) e q.color)) 0 := by
  classical
  let E := (secondPinnedAtZero s).trans (secondParentAnchorEquiv 0 p)
  let F (x : {x : Fin (s + 1) → Position // x p = 0}) :=
    A * torusPairing q (secondPhasedParentSymbol z (fun b => ((U b).1 + x.val b.1, (U b).2)) e q.color)
  have hrepin (x : Fin s → Position) :
      A * torusPairing q (secondPhasedParentSymbol z (secondParentPlacedLegs U x) e q.color) = F (E x) := by
    apply congrArg (A * ·)
    exact secondPhasedParentTest_eq_of_rooted z _ _ e q
      (parentRootedLegs_eq_of_newChildAnchor 0 p U (secondPinnedAtZero s x) e)
  have hs' : Summable F := E.summable_iff.mp (hs.congr hrepin)
  let r' : {i : Fin (s + 1) // i ≠ p} := ⟨r, hp⟩
  let Q := (secondPinnedPositions p).trans (Equiv.funSplitAt r' Position)
  let G := F ∘ Q.symm
  have hG : Summable G := Q.symm.summable_iff.mpr hs'
  have hslice (rest : {i : {i : Fin (s + 1) // i ≠ p} // i ≠ r'} → Position) :
      HasSum (fun y : Position => G (y, rest)) 0 := by
    let other := (Q.symm (0, rest)).val
    have hpos (y : Position) : (Q.symm (y, rest)).val = Function.update other r y := by
      funext i
      by_cases hi : i = p
      · subst i
        rw [(Q.symm (y, rest)).property, Function.update_of_ne hp.symm]
        exact (Q.symm (0, rest)).property.symm
      · by_cases hir : i = r
        · subst i
          simp [Q, secondPinnedPositions, Equiv.funSplitAt, Equiv.piSplitAt, r', hp]
        · rw [Function.update_of_ne hir]
          have hn : (⟨i, hi⟩ : {i : Fin (s + 1) // i ≠ p}) ≠ r' :=
            fun h => hir (congrArg Subtype.val h)
          simp [Q, secondPinnedPositions, Equiv.funSplitAt, Equiv.piSplitAt, hi, hn, other]
    refine (secondMixedChild_phased_slice_hasSum_zero r hr z hD hZ hz U hcolor other e q A).congr_fun
      (fun y => ?_)
    simp only [G, F, Function.comp_apply, hpos]
  have hG₀ : HasSum G 0 := hasSum_zero_of_product_slices hG hslice
  exact (E.hasSum_iff.mpr (Q.symm.hasSum_iff.mp hG₀)).congr_fun hrepin

end TiltedIsing.Impl.Reference.GMT17Printed
