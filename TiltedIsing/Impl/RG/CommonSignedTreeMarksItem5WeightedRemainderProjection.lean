-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderSectorProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderSmallSector

/-! # Weighted sector projection of the chronological remainder -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

private theorem repackRemainderSlot (p : Item5RemainderSlot) (word : SourceWord) (h : p.word = word) :
    (⟨word, p.degree, p.legs, p.positions⟩ : Item5RemainderSlot) = p := by
  subst word
  cases p
  rfl

/-- Sum the chronological marked remainder bounds and project onto all field
degrees. Every selected connecting path is bounded by the same occurrence's
paid segments, and the selected ordinary tags stay on the original cutoff. -/
theorem sum_weightedRemainderSector_le_of_switchEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (j m : ℕ) (F : Item5Cutoff) {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (tag : List (Option ℕ) → Prop)
    (keep : ∀ o : Item5Observation, (addressChronological X Y j o).Ix → Prop)
    (path : ∀ o : Item5Observation, (addressChronological X Y j o).ConnectingSegments)
    (hkeep : ∀ o i, keep o i → tag ((addressChronological X Y j o).ordinaryEndpoints i))
    (cap : Option (Fin (j + 1)) → ENNReal) :
    let s := infraredScale D.shell (j + 1)
    let old (i : Option (Fin (j + 1))) := i.elim X (fun k => X.replaceBefore Y k.val)
    let new (i : Option (Fin (j + 1))) := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    let w := Item5AddressFamily.allSegmentsWeight D τ tag
    let T := D.item5PositiveAddressTransport
    (∀ i, Env (item5RelativeOccurrenceRow ((old i).addressRemainderChange (new i) (j + 1))
        (T.marked (old i) (new i) (j + 1) m) F w (12 * κ) b s s) (cap i)) →
    (∑' n, jointSectorMass (kernel (fun o => ((addressChronological X Y j o).markedMass
      D F τ (keep o) (path o) : ℂ)) 1) κ b s n m) ≤ ∑ i, cap i := by
  intro s old new w T h
  let U := kernel (fun o => ((addressChronological X Y j o).markedMass D F τ (keep o) (path o) : ℂ)) 1
  let A (i : Option (Fin (j + 1))) := (old i).addressRemainderChange (new i) (j + 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hSlice i := item5RelativeCutoffMass_env_of_occurrences (A i) (T.marked (old i) (new i) (j + 1))
    F w (12 * κ) b s s (h i)
  choose B hB hsum using hSlice
  have hMass (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖U (e.1 :: e.2) n l x‖ₑ ≤ (addressChronological X Y j (.remainder e n l x)).cutoffMass F w := by
    let o := Item5Observation.remainder e n l x
    let M := (addressChronological X Y j o).markedMass D F τ (keep o) (path o)
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have he : ‖(M : ℂ)‖ₑ = ENNReal.ofReal M := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM]
    change ‖(M : ℂ)‖ₑ ≤ _
    rw [he]
    exact (addressChronological X Y j o).ofReal_markedMass_le_cutoffMass D F hτ tag (keep o) (path o) (hkeep o)
  have hProjected : (∑' n, jointSectorMass U κ b s (n + 2) m) ≤ ∑ i, cap i := by
    apply item5_sum_jointSectorMass_succ_succ_le_of_relativeEnvelope U hκ hb hs m
    refine ⟨fun r => ∑ i, B i r, ?_, ?_⟩
    · intro u r
      let p := r.atAnchor u
      have hp : p.word ≠ [] := by
        have hlen : p.word.length = m + 1 := List.length_ofFn
        intro hp
        rw [hp, List.length_nil] at hlen
        exact (Nat.succ_ne_zero m) hlen.symm
      cases hword : p.word with
      | nil => exact (hp hword).elim
      | cons e es =>
        let o := Item5Observation.remainder (e, es) p.degree p.legs p.positions
        have hAddress i :
            address (old i) (new i) j o = A i p := by
          exact congrArg (A i) (repackRemainderSlot p (e :: es) hword)
        have hcut : (addressChronological X Y j o).cutoffMass F w = ∑ i, (A i p).cutoffMass F w := by
          rw [addressChronological, Item5AddressFamily.cutoffMass_bind]
          apply Finset.sum_congr rfl
          intro i _
          cases i with
          | none => exact congrArg (fun C => C.cutoffMass F w) (hAddress none)
          | some k => exact congrArg (fun C => C.cutoffMass F w) (hAddress (some k))
        calc
          _ ≤ r.weight (12 * κ) b s s u * (addressChronological X Y j o).cutoffMass F w := by
            apply mul_le_mul_right
            rw [show (r.atAnchor u).word = e :: es from hword]
            exact hMass (e, es) p.degree p.legs p.positions
          _ = ∑ i, r.weight (12 * κ) b s s u * (A i p).cutoffMass F w := by rw [hcut, Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun i _ => hB i u r
    · rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_le_sum fun i _ => hsum i
  have hZero n (hn : n < 2) : jointSectorMass U κ b s n m = 0 := by
    have hz (e : PosWord) (l : Fin n → JetLeg) (x : Fin n → Pt) :
        U (e.1 :: e.2) n l x = 0 := by
      let o := Item5Observation.remainder e n l x
      let A := addressChronological X Y j o
      have hA := addressChronological_cutoffMass_eq_zero_of_smallDegree X Y hX hY j F hn e l x
      have hcoeff (i : A.Ix) (hi : i ∈ A.select F) : A.coefficient i = 0 := by
        have hh : ‖A.coefficient i‖ₑ ≤ A.cutoffMass F (fun _ _ _ => 1) := by
          unfold Item5AddressFamily.cutoffMass
          simp only [mul_one]
          exact Finset.single_le_sum (f := fun t => ‖A.coefficient t‖ₑ) (fun _ _ => zero_le) hi
        exact enorm_eq_zero.mp (le_antisymm (hh.trans_eq hA) zero_le)
      change (A.markedMass D F τ (keep o) (path o) : ℂ) = 0
      rw [show A.markedMass D F τ (keep o) (path o) = 0 from Finset.sum_eq_zero (by
        intro i hi
        rw [hcoeff i (Finset.mem_filter.mp hi).1, norm_zero, zero_mul]), Complex.ofReal_zero]
    unfold jointSectorMass
    refine le_antisymm (iSup_le fun u => ?_) zero_le
    have hval (e : Item5PinnedSources m u) (l : Fin n → JetLeg) (x : Fin n → Pt) :
        U (List.ofFn e.val) n l x = 0 := by
      rw [List.ofFn_succ]
      exact hz (e.val 0, List.ofFn (e.val ∘ Fin.succ)) l x
    simp only [hval, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero, le_rfl]
  change (∑' n, jointSectorMass U κ b s n m) ≤ _
  rw [tsum_eq_zero_add' ENNReal.summable, hZero 0 (by decide), zero_add,
    tsum_eq_zero_add' ENNReal.summable, hZero 1 (by decide), zero_add]
  exact hProjected

end TiltedIsing.Impl.RG.Packet3.Item5Observation
