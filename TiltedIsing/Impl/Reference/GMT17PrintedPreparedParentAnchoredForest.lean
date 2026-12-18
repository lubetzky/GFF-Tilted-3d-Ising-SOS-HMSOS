-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.Tactic

/-! # The printed forest endpoint with ordered external anchors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem torusPairing_add_continuous {j n : ℕ} (q : Probe j (n + 1))
    (A B : (Fin (n + 1) → Momentum) → ℂ) (hA : Continuous A) (hB : Continuous B) :
    torusPairing q (fun k => A k + B k) = torusPairing q A + torusPairing q B := by
  let a (p : FreeMomenta n) := A (torusConservingMomenta q.color p) *
    ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)
  let b (p : FreeMomenta n) := B (torusConservingMomenta q.color p) *
    ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)
  unfold torusPairing
  simp only [add_mul]
  rw [integral_add (f := a) (g := b) (integrable_torusTest_of_continuous q hA)
    (integrable_torusTest_of_continuous q hB), mul_add]

/-- Evaluate the selected slow occurrences in their original retained order. -/
@[expose] noncomputable def preparedParentOrderedAnchorTest {j n : ℕ} (q : Probe j n)
    (F : Fin n → PlaneField) (t : Position) : ℂ :=
  ∏ i, fieldTest q i (printedFieldTranslate t (F i))

private theorem preparedParent_pointOrdered_hasSum_anchors {j n : ℕ}
    (q : Probe j (n + 1)) (v : Fin (n + 1) → Leg) :
    HasSum (preparedParentOrderedAnchorTest q (fun i => planeFieldAt (v i)))
      (torusPairing q fun k => ∏ i, fieldSymbol (q.color i) (k i) (planeFieldAt (v i))) := by
  classical
  have hat (i : Fin (n + 1)) (t : Position) :
      fieldTest q i (printedFieldTranslate t (planeFieldAt (v i))) =
        fermiPhase (v i).2 t *
          (if (v i).2 = q.color i then packetAt (q.packet i) ((v i).1 + t) else 0) := by
    rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
    simp only [fieldTest, planeFieldAt, Finsupp.linearCombination_single, one_smul]
  by_cases h : ∀ i, (v i).2 = q.color i
  · have he (k : Fin (n + 1) → Momentum) :
        (∏ i, fieldSymbol (q.color i) (k i) (planeFieldAt (v i))) =
          ∏ i, positionCharacter (-k i) (v i).1 := by
      simp only [fieldSymbol, planeFieldAt, Finsupp.linearCombination_single, one_smul, h, ite_true]
    simp_rw [he]
    refine (preparedParent_torusPairing_hasSum_anchors q (fun i => (v i).1)).congr_fun fun t => ?_
    simp only [preparedParentOrderedAnchorTest, hat, h, ite_true, Finset.prod_mul_distrib, fermiPhase_prod]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz (k : Fin (n + 1) → Momentum) :
        (∏ i, fieldSymbol (q.color i) (k i) (planeFieldAt (v i))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [fieldSymbol, planeFieldAt, Finsupp.linearCombination_single, one_smul, ite_eq_right hi]
    simp only [hz, torusPairing, zero_mul, integral_zero, mul_zero]
    exact (show HasSum (fun _ : Position => (0 : ℂ)) 0 from hasSum_zero).congr_fun fun t => by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [hat, ite_eq_right hi, mul_zero]

/-- Restore the anchor on an ordered product of the actual finite
occurrences. There is no additional exterior permutation at this stage. -/
theorem preparedParent_orderedAnchorTest_hasSum {j n : ℕ}
    (q : Probe j (n + 1)) (F : Fin (n + 1) → PlaneField) :
    HasSum (preparedParentOrderedAnchorTest q F)
      (torusPairing q fun k => ∏ i, fieldSymbol (q.color i) (k i) (F i)) := by
  classical
  let S := Fintype.piFinset (fun i => (F i).support)
  let a (v : Fin (n + 1) → Leg) := ∏ i, F i (v i)
  let B (v : Fin (n + 1) → Leg) (k : Fin (n + 1) → Momentum) :=
    ∏ i, fieldSymbol (q.color i) (k i) (planeFieldAt (v i))
  let product := MultilinearMap.mkPiAlgebra ℂ (Fin (n + 1)) ℂ
  let L (k : Fin (n + 1) → Momentum) := product.compLinearMap
    (fun i => fieldSymbol (q.color i) (k i))
  let T (t : Position) := product.compLinearMap (fun i => (fieldTest q i).comp (printedFieldTranslate t))
  have hB (v : Fin (n + 1) → Leg) : Continuous (B v) :=
    continuous_finset_prod _ fun i _ => (continuous_fieldSymbol _ _).comp (continuous_apply i)
  have hs (k : Fin (n + 1) → Momentum) :
      (∏ i, fieldSymbol (q.color i) (k i) (F i)) = ∑ v ∈ S, a v * B v k :=
    word_eq_sum_points (L k) F
  simp_rw [hs, torusPairing_finset_sum q S _ (fun v _ => (hB v).const_mul _), torusPairing_const_mul]
  refine (hasSum_sum (s := S) fun v _ =>
    (preparedParent_pointOrdered_hasSum_anchors q v).mul_left (a v)).congr_fun fun t => ?_
  exact word_eq_sum_points (T t) F

/-- The signed printed forest at one joint placement and a specified
physical anchor. Retained occurrences use the ordered test, while the
fast forest, insertion factorial and the all-slow carry stay in place. -/
@[expose] noncomputable def preparedParentSignedForestAnchor {s d j : ℕ}
    (k : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (q : Probe j (2 * (d + 1))) (t : Position) : ℂ :=
  let M (u : ∀ i, Fin (P i).length) := fun i => (P i).get (u i)
  let degree (u : ∀ i, Fin (P i).length) := fun i => (M u i).1
  let field (u : ∀ i, Fin (P i).length) (b : PlaneSlot (degree u)) := (M u b.1).2.field b.2
  (if s = 0 then (P 0).anchorTest q t else 0) +
    ((s + 1).factorial : ℂ)⁻¹ * ∑ u : ∀ i, Fin (P i).length,
      (∏ i, (M u i).2.weight) *
        ∑ α : PlaneSlot (degree u) → Fin 4,
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree u),
            preparedParentChargeFastWeight ⟨degree u, e, fun _ => (0, 0)⟩ k z α (field u) *
              preparedParentOrderedAnchorTest q
                (fun i => preparedParentChargeComponent (α (e i)) (field u (e i))) t

/-- The exact forest expression in the printed fibre is the sum over its
physical anchors with the same signed placement data. -/
theorem preparedParentSignedForestAnchor_hasSum {s d j : ℕ}
    (k : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (q : Probe j (2 * (d + 1))) :
    HasSum (preparedParentSignedForestAnchor k z P q)
      (torusPairing q (preparedParentSignedForestSymbol k z P q.color)) := by
  classical
  let M (u : ∀ i, Fin (P i).length) := fun i => (P i).get (u i)
  let degree (u : ∀ i, Fin (P i).length) := fun i => (M u i).1
  let field (u : ∀ i, Fin (P i).length) (b : PlaneSlot (degree u)) := (M u b.1).2.field b.2
  let F (u : ∀ i, Fin (P i).length) (α : PlaneSlot (degree u) → Fin 4)
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree u)) :=
    fun i => preparedParentChargeComponent (α (e i)) (field u (e i))
  let c (u : ∀ i, Fin (P i).length) (α : PlaneSlot (degree u) → Fin 4)
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree u)) :=
    preparedParentChargeFastWeight ⟨degree u, e, fun _ => (0, 0)⟩ k z α (field u)
  let S u α e (p : Fin (2 * (d + 1)) → Momentum) :=
    c u α e * ∏ i, fieldSymbol (q.color i) (p i) (F u α e i)
  let test := @torusPairing j (2 * d + 1) q
  have hS (u) (α) (e) : Continuous (S u α e) := by
    apply Continuous.const_mul
    exact continuous_finset_prod _ fun i _ => (continuous_fieldSymbol _ _).comp (continuous_apply i)
  have h (u) (α) (e) :
      HasSum (fun t => c u α e * preparedParentOrderedAnchorTest q (F u α e) t) (test (S u α e)) := by
    have he : test (S u α e) = c u α e *
        test (fun p => ∏ i, fieldSymbol (q.color i) (p i) (F u α e i)) :=
      torusPairing_const_mul (n := 2 * d + 1) q (c u α e)
        (fun p => ∏ i, fieldSymbol (q.color i) (p i) (F u α e i))
    rw [he]
    exact (preparedParent_orderedAnchorTest_hasSum (n := 2 * d + 1) q (F u α e)).mul_left _
  let A (p : Fin (2 * (d + 1)) → Momentum) := if s = 0 then (P 0).symbol d q.color p else 0
  let B (p : Fin (2 * (d + 1)) → Momentum) :=
    ((s + 1).factorial : ℂ)⁻¹ * ∑ u : ∀ i, Fin (P i).length,
      (∏ i, (M u i).2.weight) * ∑ α, ∑ e, S u α e p
  have hA : Continuous A := by
    unfold A
    split
    · exact (P 0).continuous_symbol d q.color
    · exact continuous_const
  have hB : Continuous B := by
    unfold B
    apply Continuous.const_mul
    refine continuous_finsetSum _ fun u _ => Continuous.const_mul (continuous_finsetSum _ fun α _ =>
      continuous_finsetSum _ fun e _ => hS u α e) _
  have hSlow : HasSum (fun t => if s = 0 then (P 0).anchorTest q t else 0) (test A) := by
    by_cases hs : s = 0
    · simpa only [A, ite_eq_left hs, test] using (P 0).hasSum_anchorTest q
    · simpa only [A, ite_eq_right hs, test, torusPairing, zero_mul, integral_zero, mul_zero] using
        (show HasSum (fun _ : Position => (0 : ℂ)) 0 from hasSum_zero)
  have hFast := (hasSum_sum (s := Finset.univ) fun u _ =>
    (hasSum_sum (s := Finset.univ) fun α _ =>
      hasSum_sum (s := Finset.univ) fun e _ => h u α e).mul_left (∏ i, (M u i).2.weight)).mul_left
        ((s + 1).factorial : ℂ)⁻¹
  have hLin : test B = ((s + 1).factorial : ℂ)⁻¹ * ∑ u : ∀ i, Fin (P i).length,
      (∏ i, (M u i).2.weight) * ∑ α, ∑ e, test (S u α e) := by
    let b u (p : Fin (2 * (d + 1)) → Momentum) :=
      (∏ i, (M u i).2.weight) * ∑ α, ∑ e, S u α e p
    have hb u : Continuous (b u) :=
      Continuous.const_mul (continuous_finsetSum _ fun α _ =>
        continuous_finsetSum _ fun e _ => hS u α e) _
    calc
      test B = ((s + 1).factorial : ℂ)⁻¹ * test (fun p => ∑ u, b u p) :=
        torusPairing_const_mul (n := 2 * d + 1) q _ (fun p => ∑ u, b u p)
      _ = ((s + 1).factorial : ℂ)⁻¹ * ∑ u, test (b u) := by
        congr 1
        exact torusPairing_finset_sum (n := 2 * d + 1) q _ b (fun u _ => hb u)
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        calc
          test (b u) = (∏ i, (M u i).2.weight) * test (fun p => ∑ α, ∑ e, S u α e p) :=
            torusPairing_const_mul (n := 2 * d + 1) q _ (fun p => ∑ α, ∑ e, S u α e p)
          _ = (∏ i, (M u i).2.weight) * ∑ α, test (fun p => ∑ e, S u α e p) := by
            congr 1
            exact torusPairing_finset_sum (n := 2 * d + 1) q _ (fun α p => ∑ e, S u α e p)
              (fun α _ => continuous_finsetSum _ fun e _ => hS u α e)
          _ = _ := by
            congr 1
            apply Finset.sum_congr rfl
            intro α _
            exact torusPairing_finset_sum (n := 2 * d + 1) q _ (S u α) (fun e _ => hS u α e)
  have hAB : test (fun p => A p + B p) = test A + test B :=
    torusPairing_add_continuous q A B hA hB
  change HasSum _ (test (fun p => A p + B p))
  rw [hAB, hLin]
  exact hSlow.add hFast

end TiltedIsing.Impl.Reference.GMT17Printed
