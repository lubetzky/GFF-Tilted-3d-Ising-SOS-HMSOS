-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderSectorProjection

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SmallDegreeHasSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors

/-! # Field degree zero and one in the finite marked remainder -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_localPrepared_eq_zero_of_smallDegree
    {D : KernelChart} {j n : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e : PosWord) (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (Item5CenteredState.localState D).prepared H Γ (e.1 :: e.2) n l x = 0 := by
  rcases e with ⟨f, _ | ⟨g, gs⟩⟩
  · rw [Item5CenteredState.prepared_singleton_localState]
    split <;> simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right (ne_of_lt hn)]
  · simp [Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
      sourceRGRawNormalize, sourceRGRawAdd]

private theorem item5_cutoffMass_eq_zero_of_coefficients
    (A : Item5AddressFamily) (F : Item5Cutoff) (h : ∀ i, A.coefficient i = 0) :
    A.cutoffMass F (fun _ _ _ => 1) = 0 := by
  simp only [Item5AddressFamily.cutoffMass, h, enorm_zero, zero_mul, Finset.sum_const_zero]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The sourced degree-zero and degree-one remainder masses vanish on
the actual unmarked addresses. The identity trim carries zero endpoint
coefficients and no supported local or Wick term enters these sectors. -/
theorem addressRemainder_cutoffMass_eq_zero_of_smallDegree (B : Item5PrimitivePrefix D)
    (hB : SourceLaw B.initial) (j : ℕ) (e : PosWord)
    {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) (F : Item5Cutoff) :
    (B.addressRemainder j ⟨e.1 :: e.2, n, l, x⟩).cutoffMass F (fun _ _ _ => 1) = 0 := by
  classical
  let p : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
  have hp : p.word ≠ [] := List.cons_ne_nil _ _
  induction j with
  | zero =>
    rw [addressRemainder, ite_eq_right hp]
    exact item5_cutoffMass_eq_zero_of_coefficients _ F
      (fun _ => (hB e n l x).2 (fun h => (Nat.not_le_of_lt hn) h.1))
  | succ j ih =>
    rw [addressRemainder, Item5AddressFamily.cutoffMass_bind,
      sourcedProbeWindow_of_degree_lt_two F j e hn l x, Finset.sum_singleton,
      Item5AddressFamily.cutoffMass_scale]
    change ‖_‖ₑ * (B.addressField j p (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) = 0
    suffices h : (B.addressField j p (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) = 0 by
      rw [h, mul_zero]
    rw [addressField, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro b _
    cases b
    · rw [Item5CarryPart.addressFamily, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      rintro (_ | _) _
      · rw [Item5AddressFamily.cutoffMass_scale,
          show (B.addressRemainder j p).cutoffMass F (fun _ _ _ => 1) = 0 from ih, mul_zero]
      · rw [ite_eq_right (fun h => hp h.1)]
        exact item5_cutoffMass_eq_zero_of_coefficients _ F
          (fun _ => item5_localPrepared_eq_zero_of_smallDegree
            (D := D) (fun i : Fin (j + 1) => B.history i.val) (B.source j) e hn l x)
    · rw [addressFieldRows, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro π _
      rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind]
      have hdeg : (p.exteriorProbe D π).slot.degree < 2 := (exteriorProbe_degree D p π).symm ▸ hn
      rw [Finset.sum_eq_zero (fun v _ => (@isEmptyElim _ (fieldColor_isEmpty hdeg) (fun _ => False)
        v.1).elim), mul_zero]

/-- Each actual marked carry below field degree two is zero, including
the separate ratio and local marks. This gives zero absolute mass
before summing chronological switches. -/
theorem addressRemainderChange_cutoffMass_eq_zero_of_smallDegree (X Y : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial) (j : ℕ) (e : PosWord)
    {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) (F : Item5Cutoff) :
    (X.addressRemainderChange Y j ⟨e.1 :: e.2, n, l, x⟩).cutoffMass F (fun _ _ _ => 1) = 0 := by
  classical
  let p : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
  induction j with
  | zero =>
    rw [addressRemainderChange]
    apply item5_cutoffMass_eq_zero_of_coefficients _ F
    intro i
    change Y.initial e n l x - X.initial e n l x = 0
    rw [(hY e n l x).2 (fun h => (Nat.not_le_of_lt hn) h.1),
      (hX e n l x).2 (fun h => (Nat.not_le_of_lt hn) h.1), sub_self]
  | succ j ih =>
    rw [addressRemainderChange, Item5AddressFamily.cutoffMass_bind,
      sourcedProbeWindow_of_degree_lt_two F j e hn l x, Finset.sum_singleton,
      Item5AddressFamily.cutoffMass_scale]
    let A := X.addressRemainder j
    let C := X.addressRemainderChange Y j
    change ‖_‖ₑ * (X.addressFieldChange Y j p A (Y.addressRemainder j) C).cutoffMass
      F (fun _ _ _ => 1) = 0
    suffices h : (X.addressFieldChange Y j p A (Y.addressRemainder j) C).cutoffMass
        F (fun _ _ _ => 1) = 0 by rw [h, mul_zero]
    rw [addressFieldChange, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro b _
    cases b
    · rw [Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      rintro (_ | (_ | _)) _
      · rw [Item5AddressFamily.cutoffMass_scale,
          show (C p).cutoffMass F (fun _ _ _ => 1) = 0 from ih, mul_zero]
      · have hA : (A p).cutoffMass F (fun _ _ _ => 1) = 0 :=
          X.addressRemainder_cutoffMass_eq_zero_of_smallDegree hX j e hn l x F
        rw [Item5AddressFamily.cutoffMass_scale, hA, mul_zero]
      · apply item5_cutoffMass_eq_zero_of_coefficients _ F
        intro i
        let L := Item5CenteredState.localState D
        change L.prepared (fun k : Fin (j + 1) => Y.history k.val) (Y.source j)
          (e.1 :: e.2) n l x - L.prepared (fun k : Fin (j + 1) => X.history k.val) (X.source j)
          (e.1 :: e.2) n l x = 0
        rw [item5_localPrepared_eq_zero_of_smallDegree _ _ e hn l x,
          item5_localPrepared_eq_zero_of_smallDegree _ _ e hn l x, sub_self]
    · rw [addressFieldMarks, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro π _
      rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind]
      have hdeg : (p.exteriorProbe D π).slot.degree < 2 := (exteriorProbe_degree D p π).symm ▸ hn
      rw [Finset.sum_eq_zero (fun v _ => (@isEmptyElim _ (fieldColor_isEmpty hdeg) (fun _ => False)
        v.1).elim), mul_zero]

end Item5PrimitivePrefix

namespace Item5Observation

private theorem addressChronological_cutoffMass_eq_zero_of_smallDegree {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (j : ℕ) (F : Item5Cutoff) {n : ℕ} (hn : n < 2)
    (e : PosWord) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (addressChronological X Y j (.remainder e n l x)).cutoffMass F (fun _ _ _ => 1) = 0 := by
  let p : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
  rw [addressChronological, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_eq_zero
  rintro (_ | k) _
  · let Y₀ := X.replaceBefore Y 0
    change (X.addressRemainderChange Y₀ (j + 1) p).cutoffMass F (fun _ _ _ => 1) = 0
    exact X.addressRemainderChange_cutoffMass_eq_zero_of_smallDegree Y₀ hX hY (j + 1) e hn l x F
  · let X₀ := X.replaceBefore Y k.val
    let Y₀ := X.replaceBefore Y (k.val + 1)
    change (X₀.addressRemainderChange Y₀ (j + 1) p).cutoffMass F (fun _ _ _ => 1) = 0
    exact X₀.addressRemainderChange_cutoffMass_eq_zero_of_smallDegree Y₀ hY hY (j + 1) e hn l x F

/-- The finite chronological remainder has zero sector mass below field
degree two on every common cutoff, for any pair of initial source laws. -/
theorem finiteRemainderSector_eq_zero_of_smallDegree {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (hValid : ∀ i, D.sampler.Valid D.shell (i + 1))
    (j m : ℕ) (F : Item5Cutoff) (κ b : ℝ) {n : ℕ} (hn : n < 2) :
    jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid j 1)
      κ b (infraredScale D.shell (j + 1)) n m = 0 := by
  classical
  have hmass (e : PosWord) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      (expandChronological X Y F.1 F.2 hValid j (.remainder e n l x)).mass = 0 := by
    let o := Item5Observation.remainder e n l x
    let A := addressChronological X Y j o
    have hcut : A.cutoffMass F (fun _ _ _ => 1) = ENNReal.ofReal (A.restrict F).mass := by
      unfold Item5AddressFamily.cutoffMass Item5AddressFamily.restrict Item5FiniteExpansion.mass
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [mul_one, ofReal_norm]
    rw [restrict_addressChronological X Y hValid j o F] at hcut
    have hchron : A.cutoffMass F (fun _ _ _ => 1) = 0 :=
      addressChronological_cutoffMass_eq_zero_of_smallDegree X Y hX hY j F hn e l x
    have he := ENNReal.ofReal_eq_zero.mp (hcut.symm.trans hchron)
    exact le_antisymm he (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  unfold jointSectorMass
  refine le_antisymm (iSup_le fun u => ?_) zero_le
  have hval (e : Item5PinnedSources m u) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      finiteMassKernel X Y F.1 F.2 hValid j 1 (List.ofFn e.val) n l x = 0 := by
    rw [List.ofFn_succ]
    change ((expandChronological X Y F.1 F.2 hValid j
      (.remainder (e.val 0, List.ofFn (e.val ∘ Fin.succ)) n l x)).mass : ℂ) = 0
    rw [hmass, Complex.ofReal_zero]
  simp only [hval, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]
  exact le_rfl

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
