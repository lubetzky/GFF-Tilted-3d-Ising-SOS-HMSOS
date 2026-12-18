-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTail
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport

import all TiltedIsing.Impl.RG.RouteBTail
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimReadout
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarryColumns
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCarrySupport

/-! # The tested carry on its actual bilinear support -/

public section

open TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- On the original positive carry support the selected source trim
has absolute column mass one in common units, also at singleton order.
The two possible permutations suffice in the singleton bilinear
sector, because the predecessor has positive jet order. -/
theorem packet9_testedPositiveTrim_sum_le_of_carrySupport
    (D : KernelChart) (j m : ℕ) (F : Item5Cutoff)
    (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    (hodd : ∀ (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ)
      (l : Fin n → JetLeg) (x : Fin n → Pt), ¬ Even n →
      (A ⟨e :: es, n, l, x⟩).cutoffMass F w = 0)
    (hzero : ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt),
      (A ⟨[e], 2, fun k => (l k, JetMultiIndex.zero), x⟩).cutoffMass F w = 0) :
    (∑' u : Pt, ∑' o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o) ≤
      ∑' u : Pt, ∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
        test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b t t u i := by
  simpa only [one_mul] using
    testedPositiveTrim_sum_le_of_columns D j m F A pull w test hb ht 1
      Item5RelativeSourceSlot.CarrySupport
      (fun r hr => Item5PositiveTrimColumn.tsum_weight_le_of_carrySupport D j r hr.2 hκ hb ht)
      (fun u r i hr => item5RelativeOccurrenceRow_eq_zero_of_not_carrySupport
        A pull F w hodd hzero κ b t t u r i hr)

/-- Both original post-restart predecessors have the support required
for a unit tested trim, including after the field normalizer has
been applied. -/
theorem packet9_testedPositiveTrim_sum_le_of_normalizedPredecessors
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (hX : SourceLaw X.initial)
    (hY : SourceLaw Y.initial) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) (marked : Bool) (z : ℂ)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) :
    let B := if marked then X.addressRemainderChange Y (j + 1) else X.addressRemainder (j + 1)
    let A := item5NormalizedCarry B z
    ∀ pull : Item5RelativeOccurrenceTransport A,
      (∑' u : Pt, ∑' o : Item5PositiveTrimOccurrence D (j + 1) m (F.1.sourceTrim (j + 1)) A,
        test (o.1.1.atAnchor u).word * item5PositiveTrimRow D (j + 1) F A pull w κ b t u o) ≤
        ∑' u : Pt, ∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
          test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b t t u i := by
  intro B A pull
  have hmass (p : Item5RemainderSlot) (hz : (B p).cutoffMass F w = 0) :
      (A p).cutoffMass F w = 0 := by
    dsimp only [A, item5NormalizedCarry]
    rw [Item5AddressFamily.cutoffMass_scale, hz, mul_zero]
  refine packet9_testedPositiveTrim_sum_le_of_carrySupport D (j + 1) m F A pull w test hκ hb ht
    (fun e es n l x hn => hmass _ ?_) (fun e l x => hmass _ ?_)
  · cases marked
    · exact X.addressRemainder_positive_cutoffMass_eq_zero_of_odd hX (j + 1) e es n l x hn F w
    · exact X.addressRemainderChange_positive_cutoffMass_eq_zero_of_odd Y hX hY (j + 1) e es n l x hn F w
  · cases marked
    · exact X.addressRemainder_bilinear_zeroJet_mass_eq_zero j F e l x w
    · exact X.addressRemainderChange_bilinear_zeroJet_mass_eq_zero Y j F e l x w

/-- Read the tested selected columns as the tested cutoff masses on
the original output queries. The absolute source word is fixed in
each column fiber, so its test factors out of that fiber. -/
theorem packet9_testedPositiveTrim_tsum_eq_cutoffMass
    {m : ℕ} (D : KernelChart) (j : ℕ) (F : Item5Cutoff)
    (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) (κ b t : ℝ) (u : Pt) :
    (∑' o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      test (o.1.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u o) =
      ∑' r : Item5RelativeSourceSlot m, test (r.atAnchor u).word *
        (r.weight κ b t t u * ((r.atAnchor u).trimFamily D j A).cutoffMass F w) := by
  classical
  rw [ENNReal.tsum_sigma']
  change (∑' c : Item5PositiveTrimColumn m (F.1.sourceTrim j),
    ∑' v : (A ((c.input D j).atAnchor 0)).Ix,
      test (c.1.atAnchor u).word * item5PositiveTrimRow D j F A pull w κ b t u ⟨c, v⟩) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  let Z := Item5SourceTrimAddress.window (F.1.sourceTrim j) r.posWord (r.1 + 2)
  let W := r.weight κ b t t u
  let f (i : Item5SourceTrimAddress) :=
    ‖(r.relativeTrimProbe D j i).weight‖ₑ * (A ((r.trimInput D j i).atAnchor u)).cutoffMass F w
  let a := test (r.atAnchor u).word
  change (∑' i : Z, ∑' v, a * item5PositiveTrimRow D j F A pull w κ b t u ⟨⟨r, i⟩, v⟩) = _
  calc
    _ = ∑' i : Z, a * (W * f i.val) := by
      refine tsum_congr fun i => ?_
      rw [ENNReal.tsum_mul_left]
      exact congrArg (a * ·) (relativeOccurrence_tsum_eq_cutoffMass
        A pull F (r.trimInput D j i.val) w u (r.relativeTrimProbe D j i.val).weight W)
    _ = a * (W * ∑' i : Z, f i.val) := by simp only [ENNReal.tsum_mul_left]
    _ = a * (W * ∑ i ∈ Z, f i) := by
      rw [tsum_fintype]
      exact congrArg (fun v => a * (W * v)) (Finset.sum_attach Z f)
    _ = _ := by rw [r.cutoffMass_trimFamily_eq]

/-- The tested predecessor has the corresponding cutoff readout at
each restored word. Its field and source labels are those of the
selected trim's input query. -/
theorem packet9_testedPredecessor_tsum_eq_cutoffMass
    {m : ℕ} (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) (κ b t : ℝ) (u : Pt) :
    (∑' i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix,
      test (i.1.atAnchor u).word * item5RelativeOccurrenceRow A (pull m) F w κ b t t u i) =
      ∑' r : Item5RelativeSourceSlot m, test (r.atAnchor u).word *
        (r.weight κ b t t u * (A (r.atAnchor u)).cutoffMass F w) := by
  classical
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun r => ?_
  change (∑' v : (A (r.atAnchor 0)).Ix, test (r.atAnchor u).word *
    item5RelativeOccurrenceRow A (pull m) F w κ b t t u ⟨r, v⟩) = _
  rw [ENNReal.tsum_mul_left]
  apply congrArg (test (r.atAnchor u).word * ·)
  simpa only [item5RelativeOccurrenceRow, one_mul, enorm_one] using
    relativeOccurrence_tsum_eq_cutoffMass A pull F r w u 1 (r.weight κ b t t u)

/-- On either actual normalized predecessor, every tested trim cutoff
is bounded by its input cutoff in the same shell units. -/
theorem packet9_testedTrimCutoff_le_of_normalizedPredecessors
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (hX : SourceLaw X.initial)
    (hY : SourceLaw Y.initial) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (test : SourceWord → ENNReal) (marked : Bool) (z : ℂ)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) :
    let B := if marked then X.addressRemainderChange Y (j + 1) else X.addressRemainder (j + 1)
    let A := item5NormalizedCarry B z
    (∑' (u : Pt) (r : Item5RelativeSourceSlot m), test (r.atAnchor u).word *
      (r.weight κ b t t u * ((r.atAnchor u).trimFamily D (j + 1) A).cutoffMass F w)) ≤
      ∑' (u : Pt) (r : Item5RelativeSourceSlot m), test (r.atAnchor u).word *
        (r.weight κ b t t u * (A (r.atAnchor u)).cutoffMass F w) := by
  intro B A
  let pullB : Item5RelativeOccurrenceTransport B := by
    cases marked
    · exact D.item5PositiveAddressTransport.remainder X (j + 1)
    · exact D.item5PositiveAddressTransport.marked X Y (j + 1)
  let pull : Item5RelativeOccurrenceTransport A := pullB
  simpa only [packet9_testedPositiveTrim_tsum_eq_cutoffMass,
    packet9_testedPredecessor_tsum_eq_cutoffMass] using
      packet9_testedPositiveTrim_sum_le_of_normalizedPredecessors
        X Y hX hY j m F w test marked z hκ hb ht pull

end TiltedIsing.Impl.RG.Weak51
end
