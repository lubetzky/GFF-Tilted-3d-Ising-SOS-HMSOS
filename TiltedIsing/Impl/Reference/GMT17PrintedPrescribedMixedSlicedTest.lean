-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedParent
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import Mathlib.Tactic

/-! # Translation cancellation inside the actual positive-shell conserving test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Attach the actual outgoing colours and momenta to the fixed-valence mixed
child cancellation. The ordered retained embedding selects every slow wave
once and the Pfaffian keeps the original order of its fast slots. -/
private theorem printedPositiveMixedChild_ordered_parent_translation_zero
    {α : Type*} [Fintype α] [DecidableEq α] {s n : ℕ}
    (J : ℕ) (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (vertex : Fin 2 ⊕ α → Fin (s + 1)) (root : Fin (s + 1))
    (hother : ∀ i, vertex (Sum.inr i) ≠ root)
    (fast : List (Fin 2 ⊕ α)) (hfast : fast.Nodup) (hn : fast ≠ [])
    (e : Fin n ↪ (Fin 2 ⊕ α)) (hslow : ∀ b, b ∉ fast ↔ b ∈ Set.range e)
    (c : Fin n → Fin 4) (k : Fin n → Momentum)
    (hk : ∀ j i, e j = Sum.inl i → k j ∈ allowedModes (J + 1)) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        (planeGroupedConnectedPfaffian (dressedLine J z) vertex fast
          (fun b => planeFieldAt (secondMixedChildPlacedLeg u v x b)) *
        ∏ j, fieldSymbol (c j) (k j) (planeFieldAt (secondMixedChildPlacedLeg u v x (e j))))) 0 := by
  classical
  let V := secondMixedChildPlacedLeg u v
  let p : Fin 2 ⊕ α → Momentum := Function.extend e k 0
  have hp (j : Fin n) : p (e j) = k j := e.injective.extend_apply k 0 j
  let A (x : Position) (b : Fin 2 ⊕ α) :=
    if b ∈ fast then 1 else positionCharacter (-(p b)) (V x b).1
  have hk' (i : Fin 2) (hi : Sum.inl i ∉ fast) : p (Sum.inl i) ∈ allowedModes (J + 1) := by
    obtain ⟨j, hj⟩ := (hslow _).mp hi
    rw [← hj, hp]
    exact hk j i hj
  by_cases hc : ∀ j, (V 0 (e j)).2 = c j
  · have hc' (x : Position) (j : Fin n) : (V x (e j)).2 = c j := by
      have h := hc j
      cases he : e j <;> simpa only [he, V, secondMixedChildPlacedLeg, Sum.elim_inl,
        Sum.elim_inr] using h
    have hfac (x : Position) (j : Fin n) :
        fieldSymbol (c j) (k j) (planeFieldAt (V x (e j))) = A x (e j) := by
      have hs := (hslow _).mpr ⟨j, rfl⟩
      rw [fieldSymbol_point, ite_eq_left (hc' x j)]
      simp only [A, ite_eq_right hs, hp]
    have hprod (x : Position) :
        (∏ j, fieldSymbol (c j) (k j) (planeFieldAt (V x (e j)))) =
          (∏ i : Fin 2, A x (Sum.inl i)) * ∏ i : α, A 0 (Sum.inr i) := by
      simp only [hfac]
      calc
        _ = ∏ b, A x b := by
          let S : Finset (Fin 2 ⊕ α) := Finset.univ.image e
          have hS (b : Fin 2 ⊕ α) : b ∈ S ↔ b ∉ fast := by
            rw [hslow]
            simp [S, Set.mem_range]
          rw [← Finset.prod_image e.injective.injOn]
          apply Finset.prod_subset (Finset.subset_univ S)
          intro b _ hb
          have hf : b ∈ fast := by
            by_contra hf
            exact hb ((hS b).mpr hf)
          simp [A, hf]
        _ = _ := by rw [Fintype.prod_sum_type]; rfl
    let B := ∏ i : α, A 0 (Sum.inr i)
    have H := (printedPositiveMixedChild_parent_translation_zero J hJ z hz u v hcolor vertex root
      hother fast hfast hn (fun i => p (Sum.inl i)) hk').mul_right B
    rw [zero_mul] at H
    refine H.congr_fun fun x => ?_
    rw [hprod x]
    change _ = (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
      (planeGroupedConnectedPfaffian (dressedLine J z) vertex fast
        (fun b => planeFieldAt (V x b)) * (∏ i : Fin 2, A x (Sum.inl i))) * B
    ring
  · obtain ⟨j, hj⟩ := not_forall.mp hc
    have hzero (x : Position) : fieldSymbol (c j) (k j) (planeFieldAt (V x (e j))) = 0 := by
      rw [fieldSymbol_point]
      apply ite_eq_right
      intro heq
      apply hj
      cases he : e j <;> simpa only [he, V, secondMixedChildPlacedLeg, Sum.elim_inl,
        Sum.elim_inr] using heq
    refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    have hp₀ : (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (V x (e i)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hzero x)
    change _ * (_ * (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (V x (e i))))) = 0
    rw [hp₀, mul_zero, mul_zero]

/-- One mixed quadratic child has zero phased translation sum in the
actual ordered parent symbol. Empty fast complements already give zero.
In the remaining case the signed Pfaffian stays inside the summand. -/
private theorem printedPositiveMixedChild_parentOrderedSymbol_hasSum_zero {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r : Fin (s + 1)) (hr : degree r = 0)
    (J : ℕ) (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : PlaneSlot degree → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ j, (e j).1 = r → k j ∈ allowedModes (J + 1)) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        parentOrderedSymbol (dressedLine J z)
          (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e c k) 0 := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let F (x : Position) (b : PlaneSlot degree) := planeFieldAt (secondParentMoveMixedChild r hr u v x b)
  have hform (x : Position) : parentOrderedSymbol (dressedLine J z) (F x) e c k =
      if fast.isEmpty then 0 else
        planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine J z) Sigma.fst fast (F x) *
          ∏ j, fieldSymbol (c j) (k j) (F x (e j)) := rfl
  by_cases hnil : fast = []
  · refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    change _ * parentOrderedSymbol _ (F x) e c k = 0
    simp [hform, hnil]
  let E := mixedSlotEquiv degree r hr
  let fast' := fast.map E.symm
  let ext := e.trans E.symm.toEmbedding
  let V (x : Position) (b : Fin 2 ⊕ {b : PlaneSlot degree // b.1 ≠ r}) :=
    planeFieldAt (secondMixedChildPlacedLeg u (fun b : {b : PlaneSlot degree // b.1 ≠ r} => v b.val) x b)
  have hF (x : Position) : F x ∘ E = V x := by
    funext b
    exact congrArg planeFieldAt (congrFun (moveMixedChild_relabel r hr u v x) b)
  have hfast : fast'.Nodup :=
    ((planeSlots_nodup degree).filter _).map E.symm.injective
  have hne : fast' ≠ [] := fun h => hnil (List.map_eq_nil_iff.mp h)
  have hslow (b : Fin 2 ⊕ {b : PlaneSlot degree // b.1 ≠ r}) : b ∉ fast' ↔ b ∈ Set.range ext := by
    have hmem : b ∈ fast' ↔ E b ∈ fast := by simp [fast', Equiv.symm_apply_eq]
    rw [not_congr hmem]
    have hcomp : E b ∉ fast ↔ E b ∈ Set.range e := by
      simp only [fast, planeInternalSlots, List.mem_filter, planeSlots_mem, true_and,
        decide_eq_true_eq, not_not, D]
    rw [hcomp]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, E.injective (by simpa [ext] using hj)⟩,
      fun ⟨j, hj⟩ => ⟨j, by simpa [ext] using congrArg E hj⟩⟩
  have hk' (j i) (h : ext j = Sum.inl i) : k j ∈ allowedModes (J + 1) := by
    apply hk j
    have h' : e j = E (Sum.inl i) := by simpa [ext] using congrArg E h
    rw [h']
    exact mixedSlotEquiv_inl_vertex degree r hr i
  have hrest (b : {b : PlaneSlot degree // b.1 ≠ r}) : (E (Sum.inr b)).1 ≠ r :=
    b.property
  have H := (printedPositiveMixedChild_ordered_parent_translation_zero J hJ z hz u
    (fun b : {b : PlaneSlot degree // b.1 ≠ r} => v b.val) hcolor (Sigma.fst ∘ E) r hrest
    fast' hfast hne ext hslow c k hk').mul_left (planeExternalSign D)
  rw [mul_zero] at H
  refine H.congr_fun fun x => ?_
  have hpf := groupedPfaffian_relabel E (dressedLine J z) Sigma.fst fast' (F x)
  have he : fast'.map E = fast := by simp [fast', List.map_map, Function.comp_def]
  rw [hF, he] at hpf
  have hfields (j : Fin (2 * (d + 1))) : V x (ext j) = F x (e j) := by
    rw [← hF]
    simp [ext]
  change _ * parentOrderedSymbol _ (F x) e c k =
    planeExternalSign D * (_ * (_ * ∏ j, fieldSymbol (c j) (k j) (V x (ext j))))
  simp only [hform, List.isEmpty_iff, hnil, ite_false, hfields]
  rw [hpf]
  ring

/-- Integrating over the conserving probe preserves the zero translation
sum of the mixed child. The probe supplies the slow-mode guards wherever
its density product is nonzero. -/
theorem printedPositiveMixedChild_parentOrderedTest_hasSum_zero {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r : Fin (s + 1)) (hr : degree r = 0)
    (J : ℕ) (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : PlaneSlot degree → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe (J + 1) (2 * (d + 1))) :
    HasSum (fun x : Position => torusPairing q (fun k =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        parentOrderedSymbol (dressedLine J z)
          (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e q.color k)) 0 := by
  let F (x : Position) (k : Fin (2 * (d + 1)) → Momentum) :=
    (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) * parentOrderedSymbol (dressedLine J z)
      (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e q.color k
  have hF (k : Fin (2 * (d + 1)) → Momentum)
      (hk : ∀ j, (e j).1 = r → k j ∈ allowedModes (J + 1)) :
      HasSum (fun x => F x k) 0 :=
    printedPositiveMixedChild_parentOrderedSymbol_hasSum_zero r hr J hJ z hz u v hcolor e q.color k hk
  have h0 : (0 : Momentum) ∈ allowedModes (J + 1) := by
    exact zero_mem_allowedModes (J + 1)
  have hn (x : Position) (k : Fin (2 * (d + 1)) → Momentum) : ‖F x k‖ = ‖F x 0‖ := by
    unfold F
    simp only [norm_mul, norm_parentOrderedSymbol_point_eq_at_zero]
  have hC (x : Position) : Continuous (F x) :=
    continuous_const.mul (continuous_parentOrderedSymbol _ _ _ _)
  have H := torusPairing_hasSum_of_norm_bound q F hC
    (hF 0 (fun _ _ => h0)).summable.norm (fun x k => (hn x k).le)
  have hs : torusPairing q (fun k => ∑' x, F x k) = 0 := by
    unfold torusPairing
    suffices h : ∀ p : FreeMomenta (2 * d + 1),
        (∑' x : Position, F x (torusConservingMomenta q.color p)) *
          ∏ j, (q.packet j).density (torusConservingMomenta q.color p j) = 0 by
      apply mul_eq_zero_of_right
      calc
        _ = ∫ _ : FreeMomenta (2 * d + 1), (0 : ℂ) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)
        _ = 0 := MeasureTheory.integral_zero _ _
    intro p
    let k := torusConservingMomenta q.color p
    by_cases hp : ∀ j, (q.packet j).density (k j) ≠ 0
    · have hk (j : Fin (2 * (d + 1))) : k j ∈ allowedModes (J + 1) :=
        (q.packet j).supported (hp j)
      change (∑' x, F x k) * _ = 0
      rw [(hF k (fun j _ => hk j)).tsum_eq, zero_mul]
    · push_neg at hp
      obtain ⟨j, hj⟩ := hp
      change (∑' x, F x k) * (∏ i, (q.packet i).density (k i)) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  exact hs ▸ H

end TiltedIsing.Impl.Reference.GMT17Printed
