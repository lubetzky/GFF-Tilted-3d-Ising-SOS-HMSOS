-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceColorPartition
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryMarkedSlots
import Mathlib.Tactic

/-! # Centered source subtraction on retained Fourier tests -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace

/-- The angle of the product of the retained fields' signed plane waves.
It uses the same sign and complex momentum coordinates as `jetShellPhase`. -/
@[expose] noncomputable def sourceRGRetainedTestAngle {n : ℕ}
    (y : Fin n → JetLeg × (ℤ × ℤ)) (k : Fin n → ℂ) : ℝ :=
  ∑ j, jetLabelSign (y j).1.1 * inner ℝ (k j) (jetShellSite (y j).2)

/-- The complete retained test changes by just the angle of the moved
site. A contracted site has no retained index and contributes zero
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedTestAngle_sub_move {n : ℕ}
    (y : Fin n → JetLeg × (ℤ × ℤ)) (k : Fin n → ℂ)
    (i : Option (Fin n)) (u : ℤ × ℤ) :
    sourceRGRetainedTestAngle y k -
      sourceRGRetainedTestAngle (sourceShellHistoryMoveSite y i u) k =
      i.elim 0 (fun j => jetLabelSign (y j).1.1 *
        inner ℝ (k j) (jetShellSite (y j).2 - jetShellSite u)) := by
  classical
  cases i with
  | none => simp [sourceShellHistoryMoveSite]
  | some j =>
    unfold sourceRGRetainedTestAngle
    rw [← Finset.sum_sub_distrib]
    have hdiff (l : Fin n) :
        jetLabelSign (y l).1.1 * inner ℝ (k l) (jetShellSite (y l).2) -
          jetLabelSign ((sourceShellHistoryMoveSite y (some j) u) l).1.1 *
            inner ℝ (k l) (jetShellSite ((sourceShellHistoryMoveSite y (some j) u) l).2) =
          if l = j then jetLabelSign (y j).1.1 *
            inner ℝ (k j) (jetShellSite (y j).2 - jetShellSite u) else 0 := by
      by_cases h : l = j
      · subst l
        simp [sourceShellHistoryMoveSite, inner_sub_right, mul_sub]
      · simp [sourceShellHistoryMoveSite, h]
    simp_rw [hdiff]
    simp

/-- The complete retained test phase factors into the phase on the
centered sites and the exact marked displacement phase. The two marked
slots have opposite field signs, as in a source bilinear
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedTestAngle_centered {q n : ℕ}
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (hi : (z i).1.1.val % 2 = 0) (hl : (z l).1.1.val % 2 ≠ 0)
    (u : ℤ × ℤ) (k : Fin n → ℂ) :
    let y := z ∘ sourceRetainedBlock q n
    let ib := sourceRGOccurrenceInBlock (sourceRetainedBlock q n) i
    let iw := sourceRGOccurrenceInBlock (sourceRetainedBlock q n) l
    let yc := sourceShellHistoryMoveSite (sourceShellHistoryMoveSite y ib u) iw u
    sourceRGRetainedTestAngle y k =
      sourceRGRetainedTestAngle yc k + sourceRGMarkedRetainedAngle z i l u k := by
  classical
  intro y ib iw yc
  let yb := sourceShellHistoryMoveSite y ib u
  have hb := sourceRGRetainedTestAngle_sub_move y k ib u
  have hw := sourceRGRetainedTestAngle_sub_move yb k iw u
  have hblack :
      ib.elim 0 (fun j => jetLabelSign (y j).1.1 *
        inner ℝ (k j) (jetShellSite (y j).2 - jetShellSite u)) =
      ib.elim 0 (fun j => inner ℝ (k j) (jetShellSite (z i).2 - jetShellSite u)) := by
    cases h : ib with
    | none => rfl
    | some j =>
      have hji := (sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp h
      have hy : y j = z i := congrArg z hji
      change jetLabelSign (y j).1.1 * _ = _
      rw [hy]
      simp [jetLabelSign, hi]
  have hwhite :
      iw.elim 0 (fun j => jetLabelSign (yb j).1.1 *
        inner ℝ (k j) (jetShellSite (yb j).2 - jetShellSite u)) =
      -iw.elim 0 (fun j => inner ℝ (k j) (jetShellSite (z l).2 - jetShellSite u)) := by
    cases h : iw with
    | none => simp
    | some j =>
      have hjl := (sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp h
      have hy : yb j = z l := by
        cases h' : ib with
        | none => simpa only [yb, h', sourceShellHistoryMoveSite, Option.elim_none, y,
            Function.comp_apply] using congrArg z hjl
        | some j' =>
          have hj'i := (sourceRGOccurrenceInBlock_eq_some_iff _ _ _).mp h'
          have hne : j ≠ j' := by
            intro he
            subst j'
            exact hl (by rw [← hjl, hj'i]; exact hi)
          simpa only [yb, h', sourceShellHistoryMoveSite, Option.elim_some, Function.update_of_ne hne,
            y, Function.comp_apply] using congrArg z hjl
      change jetLabelSign (yb j).1.1 * _ = _
      rw [hy]
      simp [jetLabelSign, hl]
  rw [hblack] at hb
  rw [hwhite] at hw
  change sourceRGRetainedTestAngle yb k - sourceRGRetainedTestAngle yc k = _ at hw
  change sourceRGRetainedTestAngle y k = sourceRGRetainedTestAngle yc k +
    (ib.elim 0 (fun j => inner ℝ (k j) (jetShellSite (z i).2 - jetShellSite u)) -
      iw.elim 0 (fun j => inner ℝ (k j) (jetShellSite (z l).2 - jetShellSite u)))
  linarith

end TiltedIsing.Impl.RG
