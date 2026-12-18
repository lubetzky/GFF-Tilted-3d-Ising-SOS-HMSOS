-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearSectorProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearWickInput
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearDivisor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

import Mathlib.Tactic

/-! # Chronological assembly of the singleton bilinear mass -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The two Wick arity envelopes control the complete marked field mass on
the original cutoff, uniformly in the physical anchor. -/
theorem Item5PrimitivePrefix.sourceFieldMarksAtPin_le_of_wickEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) (cap : Bool → ENNReal)
    (h : ∀ flag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j flag)
      (D.item5PositiveAddressTransport.wick X Y j flag m) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (cap flag))
    (u : Pt) :
    item5SourceAddressMassAtPin (fun p =>
      (X.addressFieldMarks Y j p (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j)).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep))
      κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) m u ≤ cap true + cap false := by
  rw [X.sourceFieldMarksAtPin_eq_unary_add_branch Y j F κ b τ m u keep]
  exact add_le_add
    (X.sourceWickMarkMassAtPin_le_of_occurrenceEnvelope Y F j true κ b τ m u keep _ (h true))
    (X.sourceWickMarkMassAtPin_le_of_occurrenceEnvelope Y F j false κ b τ m u keep _ (h false))

namespace Item5PrescribedExpansion

/-- At each switch, the numerator cap and the one-sided cap at the current
shell suffice for the weighted singleton bilinear. The one-sided cap is
spent only once, on the switch that changes the outgoing divisor. -/
theorem weightedBilinear_le_of_pinnedFieldBounds {D : KernelChart}
    (P Q : Item5PrescribedExpansion D)
    {κ κWide b bWide τ ρ Cend Cz Cs c₁ cΓ M δ η aIn A B : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hDiff : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (j : ℕ) (hj : j ≤ J) (F : Item5Cutoff) (tag : List (Option ℕ) → Prop) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let old (i : Option (Fin (j + 1))) := i.elim X (fun k => X.replaceBefore Y k.val)
    let new (i : Option (Fin (j + 1))) := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    let weight := Item5AddressFamily.allSegmentsWeight D τ tag
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let G := (2 : ℝ) ^ (η * (j : ℝ))
    (∀ i u,
      let birth := (i : Option (Fin (j + 1))).map Fin.val
      item5SourceAddressMassAtPin (fun p =>
        ((old i).addressFieldMarks (new i) j p ((old i).addressRemainder j)
          ((new i).addressRemainder j) ((old i).addressRemainderChange (new i) j)).cutoffMass F weight) (12 * κ) b s t 0 u ≤
      ENNReal.ofReal (A * G * (birth.elim aIn a * memory (1 / 4) j (birth.getD 0)))) →
    (∀ (i : Fin (j + 1)), i.val = j → ∀ u, item5SourceAddressMassAtPin (fun p =>
      ((old (some i)).addressFieldRows j p ((old (some i)).addressRemainder j)).cutoffMass F weight)
      (12 * κ) b s t 0 u ≤ ENNReal.ofReal (B * G)) →
    ∀ (keep : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y j o).Ix → Prop)
      (path : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y j o).ConnectingSegments),
      (∀ o i, keep o i → tag ((Item5Observation.addressChronological X Y j o).ordinaryEndpoints i)) →
      jointSectorMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological X Y j o).markedMass D F τ (keep o) (path o) : ℂ)) 2)
        κ b t 2 0 ≤ ENNReal.ofReal
          (6 * (Fintype.card (Fin 2 → JetLeg) : ℝ) *
            ((96 / 95 * A + (96 / 95) ^ 2 * B) * G * activities j (1 / 4) aIn a)) := by
  intro X Y old new weight s t G hMarked hOld keep path hkeep
  let R : ℝ := 96 / 95
  let born (i : Option (Fin (j + 1))) : Option ℕ := i.map Fin.val
  let cost (i : Option (Fin (j + 1))) := (born i).elim aIn a * memory (1 / 4) j ((born i).getD 0)
  let cap i := (R * A + R ^ 2 * B) * G * cost i
  have hR : 0 ≤ R := by unfold R; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hj' (i : Option (Fin (j + 1))) : (born i).getD 0 ≤ j := by
    cases i with
    | none => exact Nat.zero_le _
    | some k => exact Nat.le_of_lt_succ k.isLt
  have hcost (i : Option (Fin (j + 1))) : 0 ≤ cost i := by
    have ha : 0 ≤ (born i).elim aIn a := by
      cases i with
      | none => exact hDiff.1
      | some k => exact (hDiff.2.2.2 k.val ((hj' (some k)).trans hj)).1
    exact mul_nonneg ha (by unfold memory; positivity)
  have hcap i : 0 ≤ cap i :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hR hA) (mul_nonneg (sq_nonneg R) hB)) hG) (hcost i)
  have hsum : (∑ i, cost i) = activities j (1 / 4) aIn a := by
    rw [Fintype.sum_option]
    change aIn * memory (1 / 4) j 0 + ∑ i : Fin (j + 1), a i.val * memory (1 / 4) j i.val = _
    simp only [activities, mul_comm (a _) (memory _ _ _)]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => memory (1 / 4) j k * a k)]
  refine (Item5Observation.weightedBilinear_le_of_switchMass X Y j F hκ hb hτ tag keep path hkeep
    cap hcap ?_).trans_eq ?_
  · intro i e v w
    have h := Item5Observation.cutoffMass_addressBilinear_le_of_fieldMass (old i)
      (new i) j e v w F weight (show 0 ≤ 12 * κ by positivity) hb.le
    have hd := P.bilinearDivisor_le_of_admissible Q hP hQ hDiff hsmall j hj i
    have hnew : ‖(1 + (new i).outgoing j)⁻¹‖ₑ ≤ ENNReal.ofReal R := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hd.1
    have hnum := mul_le_mul' hnew (hMarked i (anchor e))
    have hold :
        ‖(1 + (new i).outgoing j)⁻¹ - (1 + (old i).outgoing j)⁻¹‖ₑ *
          item5SourceAddressMassAtPin (fun p => ((old i).addressFieldRows j p
            ((old i).addressRemainder j)).cutoffMass F weight) (12 * κ) b s t 0 (anchor e) ≤
          ENNReal.ofReal (R ^ 2 * B * G * cost i) := by
      cases i with
      | none =>
        have hz : ‖(1 + (new none).outgoing j)⁻¹ -
            (1 + (old none).outgoing j)⁻¹‖ₑ ≤ 0 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_zero]
          exact ENNReal.ofReal_le_ofReal hd.2
        rw [le_antisymm hz zero_le, zero_mul]
        exact zero_le
      | some k =>
        by_cases hk : k.val = j
        · have hd' : ‖(1 + (new (some k)).outgoing j)⁻¹ - (1 + (old (some k)).outgoing j)⁻¹‖ₑ ≤
              ENNReal.ofReal (R ^ 2 * a j) := by
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            simpa only [old, new, Option.elim, hk, ite_true, R] using hd.2
          refine (mul_le_mul' hd' (hOld k hk (anchor e))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg R) (hDiff.2.2.2 j hj).1)]
          have hc : cost (some k) = a j := by simp [cost, born, hk, memory]
          rw [hc]
          congr 1
          ring
        · have hz : ‖(1 + (new (some k)).outgoing j)⁻¹ - (1 + (old (some k)).outgoing j)⁻¹‖ₑ ≤ 0 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_zero]
            apply ENNReal.ofReal_le_ofReal
            simpa only [old, new, Option.elim, hk, ite_false] using hd.2
          rw [le_antisymm hz zero_le, zero_mul]
          exact zero_le
    have hc₁ : 0 ≤ A * G * cost i := mul_nonneg (mul_nonneg hA hG) (hcost i)
    have hc₂ : 0 ≤ R ^ 2 * B * G * cost i :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg R) hB) hG) (hcost i)
    have hf : ENNReal.ofReal R * ENNReal.ofReal (A * G * cost i) +
        ENNReal.ofReal (R ^ 2 * B * G * cost i) = ENNReal.ofReal (cap i) := by
      rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add (mul_nonneg hR hc₁) hc₂]
      congr 1
      unfold cap
      ring
    rw [← hf]
    refine le_trans ?_ (add_le_add hnum hold)
    exact h
  · simp only [cap, ← Finset.mul_sum, hsum, R]

end Item5PrescribedExpansion
end TiltedIsing.Impl.RG.Packet3
