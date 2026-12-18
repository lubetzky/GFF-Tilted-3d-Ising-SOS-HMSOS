-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPointAtlas
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingFields
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingIntegral
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import Mathlib.Tactic

/-! # The conserving integral of a connected pairing term -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- In a fixed pairing, keep the sibling legs fixed and insert the given
positions and colours into the incoming child. -/
@[expose] def printedBranchInsertLegs {s : ℕ} {degree : Fin s → ℕ} (r : Fin s)
    (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (c : {b : PlaneSlot degree // b.1 = r} → Fin 4)
    (u : {b : PlaneSlot degree // b.1 = r} → Position)
    (b : PlaneSlot degree) : Leg :=
  if h : b.1 = r then (u ⟨b, h⟩, c ⟨b, h⟩) else v ⟨b, h⟩

/-- Translation of one fixed signed connected pairing gives a supported
Fourier integral on the moving child's entire incoming tuple. The
density contains the original signed coefficient and all fixed fields. -/
theorem printedBranchPointPairing_hasSum_fourierIntegral {s d J : ℕ} (hJ : 1 ≤ J)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (D : PlaneWickDatum (s + 2) d)
    (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree))
    (ht : t ∈ pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D))
    (hc : (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤) (r : Fin (s + 2))
    (v : {b : PlaneSlot D.degree // b.1 ≠ r} → Leg)
    (c : {b : PlaneSlot D.degree // b.1 = r} → Fin 4)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (J + 1)) :
    let n := 2 * D.degree r + 1
    let V := printedBranchInsertLegs r v c
    let W (u) (x : Position) := secondParentTranslateChild (V u) r x
    ∃ (e : Fin (n + 1) ≃ {b : PlaneSlot D.degree // b.1 = r})
      (m : ℕ) (K : FreeMomenta m → FreeMomenta n) (g : FreeMomenta m → ℂ),
      Measurable K ∧ Integrable g ∧
      (∀ p, g p ≠ 0 → ∀ i, torusConservingMomenta (c ∘ e) (K p) i ∈ allowedModes J) ∧
      ∀ u, HasSum (fun x : Position =>
        (∏ b, fermiPhase (c b) x) *
          (t.1 * (t.2.map (fun l => dressedLine J z (W u x l.1) (W u x l.2))).prod *
            ∏ i, fieldSymbol (γ i) (k i) (planeFieldAt (W u x (D.external i)))))
        (∫ p, (∏ i, positionCharacter (-(torusConservingMomenta (c ∘ e) (K p) i)) (u (e i))) * g p) := by
  classical
  intro n V W
  let E := Equiv.ofBijective _ (printedBranchPairingOccurrences_bijective D t ht)
  obtain ⟨cross, side, e, f, g, he, hfix, route, hL, hR, hS⟩ :=
    printedBranchPairing_pointAtlas D t ht hc r
  let m := t.2.length - 1
  let A (i : Fin m) := (t.2.get (f i).val).1
  let B (i : Fin m) := (t.2.get (f i).val).2
  let T := E (.inl (cross, side.rev))
  let left (i : Fin m) : Bool := decide ((A i).1 = r)
  let right (i : Fin m) : Bool := decide ((B i).1 = r)
  let slow (i : Fin (Fintype.card {i : Fin (2 * (d + 1)) // (D.external i).1 = r})) :=
    k (g i).val
  let L : {i : Fin m // left i} ≃ {i : Fin m // (E (.inl ((f i).val, 0))).1 = r} :=
    Equiv.subtypeEquivRight (fun _ => of_eq decide_eq_true_eq)
  let R : {i : Fin m // right i} ≃ {i : Fin m // (E (.inl ((f i).val, 1))).1 = r} :=
    Equiv.subtypeEquivRight (fun _ => of_eq decide_eq_true_eq)
  let Rte := route.trans (L.symm.sumCongr (R.symm.sumCongr (Equiv.refl _)))
  let K := printedBranchIncomingMomenta left right Rte slow
  have hKm : Measurable K := printedBranchIncomingMomenta_measurable left right Rte slow
  have hZero :
      (∃ i, (V 0 (D.external i)).2 ≠ γ i) ∨
        (∃ l ∈ t.2, (V 0 l.1).2 ≠ (V 0 l.2).2) ∨
        ((∀ i, (V 0 (D.external i)).2 = γ i) ∧
          (∀ l ∈ t.2, (V 0 l.1).2 = (V 0 l.2).2)) := by
    by_cases h₁ : ∀ i, (V 0 (D.external i)).2 = γ i
    · by_cases h₂ : ∀ l ∈ t.2, (V 0 l.1).2 = (V 0 l.2).2
      · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
      · push Not at h₂
        exact Or.inr (Or.inl h₂)
    · push Not at h₁
      exact Or.inl h₁
  have hColor (u) (x) (b) : (W u x b).2 = (V 0 b).2 := by
    simp only [W, secondParentTranslateChild, V, printedBranchInsertLegs]
    split <;> rfl
  rcases hZero with ⟨i, hi⟩ | ⟨l, hl, hneq⟩ | ⟨hret, hpair⟩
  · refine ⟨e, m, K, 0, hKm, integrable_zero _ _ _, by simp, fun u => ?_⟩
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    refine hasSum_zero.congr_fun fun x => ?_
    have h : fieldSymbol (γ i) (k i) (planeFieldAt (W u x (D.external i))) = 0 := by
      rw [fieldSymbol_point, hColor, ite_eq_right hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero, mul_zero]
  · refine ⟨e, m, K, 0, hKm, integrable_zero _ _ _, by simp, fun u => ?_⟩
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    refine hasSum_zero.congr_fun fun x => ?_
    have h : dressedLine J z (W u x l.1) (W u x l.2) = 0 := by
      change planeCovariance _ _ _ _ = 0
      rw [planeCovariance, hColor, hColor, ite_eq_right hneq]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨l, hl, h⟩), mul_zero, zero_mul, mul_zero]
  · let a (i : Fin m) := (V 0 (A i)).1
    let b (i : Fin m) := (V 0 (B i)).1
    let col (i : Fin m) := (V 0 (A i)).2
    let S := {i : Fin (2 * (d + 1)) // (D.external i).1 = r}
    let S' := {i : Fin (2 * (d + 1)) // (D.external i).1 ≠ r}
    let F := ∏ i : S', positionCharacter (-(k i.val)) (V 0 (D.external i.val)).1
    let ε := (if side = 0 then (1 : ℂ) else -1)
    obtain ⟨G, hG, hGsup, hGval⟩ :=
      printedBranchPairingFields_hasSum_on_conservingSupport hJ z hz (c ∘ e) (V 0 T).1
        a b col left right Rte slow
        (fun i => positiveAllowedModes_subset hJ (by omega) (hk (g i).val)) (t.1 * ε * F)
    refine ⟨e, m, K, G, hKm, hG, hGsup, fun u => (hGval (u ∘ e)).congr_fun fun x => ?_⟩
    have hleft (i : {i : Fin m // left i}) :
        (e (Rte.symm (.inl i)).succ).val = A i.val := hL (L i)
    have hright (i : {i : Fin m // right i}) :
        (e (Rte.symm (.inr (.inl i))).succ).val = B i.val := hR (R i)
    have hslow (i : Fin (Fintype.card S)) :
        (e (Rte.symm (.inr (.inr i))).succ).val = D.external (g i).val := hS i
    have hpos (b : PlaneSlot D.degree) (i : Fin (n + 1)) (hi : (e i).val = b) :
        (W u x b).1 = u (e i) + x := by
      subst b
      simp [W, V, secondParentTranslateChild, printedBranchInsertLegs, (e i).property]
    have hpos' (b : PlaneSlot D.degree) (hb : b.1 ≠ r) : (W u x b).1 = (V 0 b).1 := by
      simp [W, V, secondParentTranslateChild, printedBranchInsertLegs, hb]
    have hEnd : (V 0 T).2 = c (e 0) := by
      have hp := hpair (t.2.get cross) (List.get_mem _ _)
      change (V 0 (t.2.get cross).1).2 = (V 0 (t.2.get cross).2).2 at hp
      rw [show c (e 0) = (V 0 (e 0).val).2 by simp [V, printedBranchInsertLegs, (e 0).property], he]
      fin_cases side
      · exact hp.symm
      · exact hp
    have hDist :
        dressedLine J z (W u x (E (.inl (cross, side)))) (W u x T) =
          dressedLine J z (x + u (e 0), c (e 0)) ((V 0 T).1, c (e 0)) := by
      congr 1
      · apply Prod.ext
        · rw [hpos _ 0 he, add_comm]
        · rw [hColor, ← he]
          simp [V, printedBranchInsertLegs, (e 0).property]
      · exact Prod.ext (hpos' _ hfix) ((hColor _ _ _).trans hEnd)
    have hProd := printedBranchCrossing_pairingProduct J z hz (W u x) t.2 cross side
    have hfast : (t.2.map (fun l => dressedLine J z (W u x l.1) (W u x l.2))).prod =
        ε * (dressedLine J z (x + u (e 0), c (e 0)) ((V 0 T).1, c (e 0)) *
          ∏ i : Fin m, dressedLine J z (W u x (A i)) (W u x (B i))) := by
      rw [hProd]
      change ε * (dressedLine J z (W u x (E (.inl (cross, side)))) (W u x T) * _) = _
      rw [hDist]
      congr 2
      exact (Fintype.prod_equiv f _ _ (fun _ => rfl)).symm
    have hLeg (i : Fin m) :
        dressedLine J z (W u x (A i)) (W u x (B i)) =
          dressedLine J z
            ((if h : left i then u (e (Rte.symm (.inl ⟨i, h⟩)).succ) else a i) +
              (if left i then x else 0), col i)
            ((if h : right i then u (e (Rte.symm (.inr (.inl ⟨i, h⟩))).succ) else b i) +
              (if right i then x else 0), col i) := by
      have hEqColor := hpair (t.2.get (f i).val) (List.get_mem _ _)
      congr 1
      · apply Prod.ext
        · by_cases hi : left i
          · rw [dite_eq_left hi, ite_eq_left hi, hpos _ _ (hleft ⟨i, hi⟩)]
          · rw [dite_eq_right hi, ite_eq_right hi, add_zero, hpos' _ (by simpa [left] using hi)]
        · exact hColor _ _ _
      · apply Prod.ext
        · by_cases hi : right i
          · rw [dite_eq_left hi, ite_eq_left hi, hpos _ _ (hright ⟨i, hi⟩)]
          · rw [dite_eq_right hi, ite_eq_right hi, add_zero, hpos' _ (by simpa [right] using hi)]
        · exact (hColor _ _ _).trans hEqColor.symm
    have hFerm : (∏ b, fermiPhase (c b) x) = ∏ i, fermiPhase (c (e i)) x :=
      (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    have hRetain := printedBranchRetainedWaves_factor D r (V u) x γ k
    have hγ (i) : (V u (D.external i)).2 = γ i := (hColor u 0 _).trans (hret i)
    dsimp only at hRetain
    rw [ite_eq_left hγ] at hRetain
    have hSlowSum : (∑ i : S, k i.val) = ∑ i, slow i :=
      (Fintype.sum_equiv g _ _ (fun _ => rfl)).symm
    have hSlowProd :
        (∏ i : S, positionCharacter (-(k i.val)) (V u (D.external i.val)).1) =
          ∏ i : Fin (Fintype.card S), positionCharacter (-(slow i))
            (u (e (Rte.symm (.inr (.inr i))).succ)) := by
      symm
      apply Fintype.prod_equiv g
      intro i
      have heSlow : e (Rte.symm (.inr (.inr i))).succ =
          ⟨D.external (g i).val, (g i).property⟩ := Subtype.ext (hslow i)
      rw [heSlow]
      simp [slow, V, printedBranchInsertLegs, (g i).property]
    have hFixedProd :
        (∏ i : S', positionCharacter (-(k i.val)) (V u (D.external i.val)).1) = F := by
      apply Finset.prod_congr rfl
      intro i _
      simp [V, printedBranchInsertLegs, i.property]
    rw [hfast, hFerm, hRetain, hSlowSum, hSlowProd, hFixedProd]
    simp_rw [hLeg]
    simp only [Function.comp_apply, ε, F]
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
