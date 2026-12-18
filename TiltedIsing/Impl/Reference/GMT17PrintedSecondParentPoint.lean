-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourAverage
import Mathlib.Tactic

/-! # The finite signed conversion from a resolved parent to a rooted Wick datum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Shift the complete parent word so the first retained occurrence
is at the origin. The external embedding itself stays fixed. -/
def parentRootedLegs {s d : ℕ} {degree : Fin s → ℕ}
    (u : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    PlaneSlot degree → Leg :=
  fun b => ((u b).1 - (u (e 0)).1, (u b).2)

private theorem parentOrderedSymbol_eq_wick (K : PlaneKernel) (z : ℝ)
    {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (u : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let D := planeTopContourWick (u, e)
    let w := planeTopContourOutput (u, e)
    let P := ∏ i, K (degree i) (fun b => u ⟨i, b⟩) *
      ∏ b : Fin (2 * (degree i + 1)), fermiPhase (u ⟨i, b⟩).2 (u ⟨i, b⟩).1
    P * parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b)) e c k =
      ((2 * (d + 1)).factorial : ℂ) *
      (∏ i, fermiPhase (w i).2 (w i).1 * fieldSymbol (c i) (k i) (planeFieldAt (w i))) *
        planeWickTerm (planeCovariance 1 z) K w D := by
  classical
  intro D w P
  have hrestore : planeDatumLeg D w = u := planeTopContourWick_restore (u, e)
  have hpf := planeGroupedConnectedPfaffian_at (dressedLine 1 z) D w
  rw [hrestore] at hpf
  have hfast :
      (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)) =
        planeInternalSlots D := rfl
  have hsign :
      planeExternalSign (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d) =
        planeExternalSign D := rfl
  unfold parentOrderedSymbol
  dsimp only
  rw [hfast, hsign, hpf, planeWickTerm_eq_topPhasedLine]
  split_ifs
  · simp
  · rw [planeConnectedPfaffian_topPhasedLine, hrestore]
    have hphase :
        (∏ i, ∏ b : Fin (2 * (degree i + 1)),
          fermiPhase (u ⟨i,b⟩).2 (u ⟨i,b⟩).1) =
          (∏ i, fermiPhase (w i).2 (w i).1) *
            ∏ b : {b : PlaneSlot degree // b ∉ Set.range e}, fermiPhase (u b.val).2 (u b.val).1 := by
      rw [← Fintype.prod_sigma (fun b : PlaneSlot degree => fermiPhase (u b).2 (u b).1)]
      let phase (b : PlaneSlot degree) := fermiPhase (u b).2 (u b).1
      let E := Equiv.ofInjective e e.injective
      have houter : (∏ i, fermiPhase (w i).2 (w i).1) =
          ∏ b : Set.range e, phase b.val :=
        Fintype.prod_equiv E _ _ fun _ => rfl
      rw [houter]
      convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) phase).symm using 2
      congr 1
      exact congrArg (fun F : Fintype (Set.range e) => @Finset.univ _ F) (Subsingleton.elim _ _)
    have hn : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [P, Finset.prod_mul_distrib] at ⊢
    rw [hphase]
    change _ =
      _ * ((∏ i, fermiPhase (w i).2 (w i).1) *
        ∏ i, fieldSymbol (c i) (k i) (planeFieldAt (w i))) *
        (_ * planeExternalSign D *
          (_ * planeConnectedPfaffian (planeCovariance 1 z) D w) *
          ∏ i, K (degree i) (fun b => u ⟨i, b⟩))
    have hW :
        (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (u (e i)))) =
          ∏ i, fieldSymbol (c i) (k i) (planeFieldAt (w i)) := rfl
    rw [hW]
    calc
      _ = ( ( (2 * (d + 1)).factorial : ℂ) *
          ((2 * (d + 1)).factorial : ℂ)⁻¹) * _ := by
        rw [mul_inv_cancel₀ hn, one_mul]
      _ = _ := by simp only [dressedLine]; ring

private theorem fieldSymbol_point (c : Fin 4) (k : Momentum) (x : Leg) :
    fieldSymbol c k (planeFieldAt x) = if x.2 = c then positionCharacter (-k) x.1 else 0 :=
  fieldSymbol_at c k x.1 x.2

private theorem parentPhaseTest_translate {d : ℕ}
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (w : Fin (2 * (d + 1)) → Leg) (t : Position) :
    let k := torusConservingMomenta c p
    (∏ i, fermiPhase ((translateTopLeg t ∘ w) i).2 ((translateTopLeg t ∘ w) i).1 *
      fieldSymbol (c i) (k i) (planeFieldAt ((translateTopLeg t ∘ w) i))) =
      ∏ i, fermiPhase (w i).2 (w i).1 * fieldSymbol (c i) (k i) (planeFieldAt (w i)) := by
  classical
  intro k
  have h (i : Fin (2 * (d + 1))) :
      fermiPhase ((translateTopLeg t ∘ w) i).2 ((translateTopLeg t ∘ w) i).1 *
          fieldSymbol (c i) (k i) (planeFieldAt ((translateTopLeg t ∘ w) i)) =
      (fermiPhase (c i) t * positionCharacter (-k i) t) *
        (fermiPhase (w i).2 (w i).1 * fieldSymbol (c i) (k i) (planeFieldAt (w i))) := by
    simp only [Function.comp_apply, translateTopLeg, fieldSymbol_point,
      fermiPhase_add, positionCharacter_add]
    split_ifs with h
    · rw [h]
      ring
    · simp
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib,
    show (∏ i, fermiPhase (c i) t * positionCharacter (-k i) t) = 1 from
      torusConserving_translationFactor c p t, one_mul]

/-- At fixed resolved child words and one ordered retained embedding, the
signed parent term with its original insertion factorial equals the rooted
native Wick symbol on the conserving torus. The internal positions, the Fermi
phases, and the retained slots are transported together. -/
theorem parentOrderedSymbol_eq_secondOrderedWickSymbol (K : PlaneKernel)
    (hK : PlaneTranslationInvariant K) (z : ℝ)
    {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (u : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    let V := parentRootedLegs u e
    let D := planeTopContourWick (V, e)
    let w : RootedTopWord d := ⟨planeTopContourOutput (V, e), sub_self _⟩
    let P := ∏ i, K (degree i) (fun b => u ⟨i, b⟩) *
      ∏ b : Fin (2 * (degree i + 1)), fermiPhase (u ⟨i, b⟩).2 (u ⟨i, b⟩).1
    ((s + 1).factorial : ℂ)⁻¹ * P *
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b)) e c k =
        secondOrderedWickSymbol K z c ⟨s, w, D⟩ k := by
  classical
  intro k V D w P
  let t := -(u (e 0)).1
  let B := planeTopContourWick (u, e)
  let v := planeTopContourOutput (u, e)
  have hw : w.val = translateTopLeg t ∘ v := by
    funext i
    change ((u (e i)).1 - (u (e 0)).1, (u (e i)).2) =
      ((u (e i)).1 + -(u (e 0)).1, (u (e i)).2)
    rw [sub_eq_add_neg]
  have hD : D = translateTopDatum t B := by
    unfold D B translateTopDatum V parentRootedLegs translateTopLeg
    simp only [sub_eq_add_neg, t]
    rfl
  have hWick := secondPlaneWickTerm_translate K (z : ℂ) hK t B v
  rw [← hw, ← hD] at hWick
  rw [mul_assoc, parentOrderedSymbol_eq_wick]
  change _ = _
  unfold secondOrderedWickSymbol
  rw [hWick]
  have hTest :
      (∏ i, fermiPhase (v i).2 (v i).1 * fieldSymbol (c i) (k i) (planeFieldAt (v i))) =
        topProbeWeight c k w * (∏ i, fermiPhase (w.val i).2 (w.val i).1) := by
    have ht := parentPhaseTest_translate c p v t
    change (∏ i, fermiPhase ((translateTopLeg t ∘ v) i).2 ((translateTopLeg t ∘ v) i).1 *
      fieldSymbol (c i) (k i) (planeFieldAt ((translateTopLeg t ∘ v) i))) = _ at ht
    rw [← hw] at ht
    rw [← ht, Finset.prod_mul_distrib, mul_comm]
    congr 1
    unfold topProbeWeight
    simp only [fieldSymbol_point]
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro i _
      simp only [congrFun h i, ite_true]
    · obtain ⟨i, hi⟩ : ∃ i, (w.val i).2 ≠ c i := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [hTest]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
