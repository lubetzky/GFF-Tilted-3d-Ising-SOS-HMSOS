-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Recover a finite orientation cylinder from its source tests -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

noncomputable section

local instance coefficientRgSectorCylinderFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

open Classical in
/-- A prescribed finite orientation cylinder can be read from finitely
many values of the actual torus source generating function. Each marked
edge is evaluated at either zero or the common source value `t`.
Thus the source comparison can be used directly on a source polydisc
(eq. (5.56) [`eq:tuned-sector-source`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgPMFSourceMgf_allPresent_eq
    {T : RGTorusShape} (P : PMF (RGTorusPerfectEdgeMatching T))
    (E : Finset CoefficientRgEdge) (t : ℂ) :
    let A (S : Finset E) : CoefficientRgFiniteSource E := fun e => if e ∈ S then t else 0
    let present (M : RGTorusPerfectEdgeMatching T) (e : E) :=
      rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.val.1)) = e.val.2
    (Complex.exp t - 1) ^ E.card *
        Complex.ofReal (coefficientRgPMFEventMass P (fun M => ∀ e : E, present M e)) =
      ∑ S ∈ (Finset.univ : Finset E).powerset,
        (-1 : ℂ) ^ S.card *
          coefficientRgPMFSourceMgf P E (A (Finset.univ \ S)) := by
  classical
  intro A present
  let bit (M : RGTorusPerfectEdgeMatching T) (e : E) : ℂ := if present M e then 1 else 0
  let W (M : RGTorusPerfectEdgeMatching T) : ℂ := Complex.ofReal (P M).toReal
  have hf (M : RGTorusPerfectEdgeMatching T) :
      (∏ e : E, (Complex.exp (t * bit M e) - 1)) =
        if ∀ e : E, present M e then (Complex.exp t - 1) ^ E.card else 0 := by
    by_cases h : ∀ e : E, present M e
    · simp [bit, h]
    · obtain ⟨e, he⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [bit, he])
  have ht (M : RGTorusPerfectEdgeMatching T) (S : Finset E) :
      (∏ e ∈ S, Complex.exp (t * bit M e)) =
        Complex.exp (∑ e : E, A S e * bit M e) := by
    rw [← Complex.exp_sum]
    congr 1
    calc
      _ = ∑ e ∈ Finset.univ.filter (· ∈ S), t * bit M e := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_filter]
        simp only [A, ite_mul, zero_mul]
  have hrow (M : RGTorusPerfectEdgeMatching T) :
      (∏ e : E, (Complex.exp (t * bit M e) - 1)) =
        ∑ S ∈ (Finset.univ : Finset E).powerset,
          (-1 : ℂ) ^ S.card * Complex.exp
            (∑ e : E, A (Finset.univ \ S) e * bit M e) := by
    rw [Finset.prod_sub]
    simp only [Finset.prod_const_one, mul_one, ht]
  have hmass : Complex.ofReal (coefficientRgPMFEventMass P (fun M => ∀ e : E, present M e)) =
      ∑ M, if ∀ e : E, present M e then W M else 0 := by
    unfold coefficientRgPMFEventMass
    rw [ENNReal.toReal_sum (fun M _ => by
      split_ifs
      · exact P.apply_ne_top M
      · exact ENNReal.zero_ne_top), Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    split_ifs <;> simp [W]
  rw [hmass, Finset.mul_sum]
  change (∑ M, (Complex.exp t - 1) ^ E.card * (if ∀ e : E, present M e then W M else 0)) = _
  calc
    _ = ∑ M, W M * ∏ e : E, (Complex.exp (t * bit M e) - 1) := by
      apply Finset.sum_congr rfl
      intro M _
      rw [hf]
      split_ifs <;> simp [mul_comm]
    _ = _ := by
      simp only [hrow, Finset.mul_sum, coefficientRgPMFSourceMgf]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro M _
      change W M * ((-1 : ℂ) ^ S.card * _) = (-1 : ℂ) ^ S.card * (W M * _)
      rw [mul_left_comm]

end

end TiltedIsing.Impl.RG
