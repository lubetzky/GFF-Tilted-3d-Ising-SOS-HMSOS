-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField
import Mathlib.Tactic

/-! # Inherited marked carry at its original successor addresses -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The original carry label and its inherited mark. Both enclosing
labels are retained, even if their physical field positions coincide
with positions at other labels. -/
def markedCarryEmbed (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) :
    (X.addressRemainderChange Y j p).Ix ↪ (X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).Ix where
  toFun i := ⟨false, .inl (), i⟩
  inj' := by
    intro i v h
    exact (Sigma.mk.inj_iff.mp (Sigma.mk.inj_iff.mp h).2.eq).2.eq

/-- Retain exactly the inherited marked carry of the original trim
input. Every coefficient and occurrence address is unchanged. -/
noncomputable def markedInheritedTrimInput (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Item5AddressFamily :=
  { X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) with
    select := fun F => ((X.addressRemainderChange Y j p).select F).map (X.markedCarryEmbed Y j p) }

/-- The embedded predecessor has the same selection in the original
field, since the two enclosing label windows are complete. -/
theorem markedCarryEmbed_mem_select (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) (i : (X.addressRemainderChange Y j p).Ix) :
    X.markedCarryEmbed Y j p i ∈ (X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).select F ↔
      i ∈ (X.addressRemainderChange Y j p).select F := by
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  let A := X.addressRemainderChange Y j
  let B : Bool → Item5AddressFamily
    | false => Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j)
        p (X.addressRemainder j) A
    | true => X.addressFieldMarks Y j p (X.addressRemainder j) (Y.addressRemainder j) A
  change (⟨false, .inl (), i⟩ : Σ k, (B k).Ix) ∈
    (Finset.univ : Finset Bool).sigma (fun k => (B k).select F) ↔ _
  rw [Finset.mem_sigma, and_iff_right (Finset.mem_univ false)]
  let C : Item5CarryMark p → Item5AddressFamily
    | .inl _ => (A p).scale ((1 + KernelChart.z K)⁻¹ ^ (p.degree / 2))
    | .inr (.inl k) => (X.addressRemainder j p).scale
        (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
          (fun _ => (1 + KernelChart.z K)⁻¹) k)
    | .inr (.inr _) => .single
        ((Item5CenteredState.localState D).prepared K (Y.source j) p.word p.degree p.legs p.positions -
          (Item5CenteredState.localState D).prepared H (X.source j) p.word p.degree p.legs p.positions)
  change (⟨.inl (), i⟩ : Σ k, (C k).Ix) ∈
    (Finset.univ : Finset (Item5CarryMark p)).sigma (fun k => (C k).select F) ↔ _
  constructor
  · intro hi
    exact (Finset.mem_sigma.mp hi).2
  · intro hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hi⟩

/-- The carry selection is a subfamily of the original field cutoff. -/
theorem markedInheritedTrimInput_select_subset (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) :
    (X.markedInheritedTrimInput Y j p).select F ⊆ (X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).select F := by
  intro v hv
  change v ∈ ((X.addressRemainderChange Y j p).select F).map (X.markedCarryEmbed Y j p) at hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
  exact (X.markedCarryEmbed_mem_select Y j p F i).mpr hi

/-- The inherited restriction uses the original relative transport of
the carry and Wick occurrence labels. -/
noncomputable def markedInheritedTrimInputTransport (X Y : Item5PrimitivePrefix D)
    (j : ℕ) : Item5RelativeOccurrenceTransport (X.markedInheritedTrimInput Y j) :=
  fun _ u r => (X.translateFieldChange Y j u (X.translateRemainder u j)
    (Y.translateRemainder u j) (X.translateRemainderChange Y u j) (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun p => (X.markedInheritedTrimInput Y j p).Ix)
      (r.atAnchor_eq_translate_zero u).symm))

private theorem markedCarryEmbed_cast (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q) (i : (X.addressRemainderChange Y j p).Ix) :
    Equiv.cast (congrArg (fun s => (X.addressFieldChange Y j s (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j)).Ix) h)
      (X.markedCarryEmbed Y j p i) =
      X.markedCarryEmbed Y j q
        (Equiv.cast (congrArg (fun s => (X.addressRemainderChange Y j s).Ix) h) i) := by
  subst q
  rfl

private theorem markedCarryEmbed_transport (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m) (v : (X.addressRemainderChange Y j (r.atAnchor 0)).Ix) :
    X.markedInheritedTrimInputTransport Y j m u r (X.markedCarryEmbed Y j (r.atAnchor 0) v) =
      X.markedCarryEmbed Y j (r.atAnchor u) (D.item5PositiveAddressTransport.marked X Y j m u r v) := by
  let p := r.atAnchor 0
  let h := X.translateFieldChange Y j u (X.translateRemainder u j)
    (Y.translateRemainder u j) (X.translateRemainderChange Y u j)
  have he : h p (X.markedCarryEmbed Y j p v) =
      X.markedCarryEmbed Y j (p.translateSources u) (X.translateRemainderChange Y u j p v) := by
    rfl
  change Equiv.cast (congrArg (fun s => (X.addressFieldChange Y j s (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j)).Ix)
    (r.atAnchor_eq_translate_zero u).symm) (h p (X.markedCarryEmbed Y j p v)) = _
  rw [he, X.markedCarryEmbed_cast Y j (r.atAnchor_eq_translate_zero u).symm]
  rfl

private theorem markedCarry_selected_row_eq (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) (c : Item5PositiveTrimColumn m (F.1.sourceTrim j))
    (v : (X.addressRemainderChange Y j ((c.input D j).atAnchor 0)).Ix) :
    item5PositiveTrimRow D j F (X.markedInheritedTrimInput Y j)
      (X.markedInheritedTrimInputTransport Y j) w κ b t u
      ⟨c, X.markedCarryEmbed Y j ((c.input D j).atAnchor 0) v⟩ =
    item5PositiveTrimRow D j F (item5NormalizedCarry (X.addressRemainderChange Y j) (Y.history j).2)
      (D.item5PositiveAddressTransport.marked X Y j) w κ b t u ⟨c, v⟩ := by
  let r := c.input D j
  let p := r.atAnchor u
  let A := X.addressRemainderChange Y j
  let B := X.markedInheritedTrimInput Y j
  let embed := X.markedCarryEmbed Y j p
  let i := D.item5PositiveAddressTransport.marked X Y j m u r v
  let P := (c.1.relativeTrimProbe D j c.2.val).weight
  let W := c.1.weight κ b t t u
  have he := X.markedCarryEmbed_transport Y j m u r v
  have hsel : embed i ∈ (B p).select F ↔ i ∈ (A p).select F := by
    change embed i ∈ ((A p).select F).map embed ↔ _
    exact Finset.mem_map' embed
  let v' := X.markedInheritedTrimInputTransport Y j m u r (X.markedCarryEmbed Y j (r.atAnchor 0) v)
  unfold item5PositiveTrimRow
  dsimp only
  change (if v' ∈ (B p).select F then
    W * (‖P * (B p).coefficient v'‖ₑ *
      w ((B p).ordinaryEndpoints v') ((B p).wickLinks v') ((B p).endpointLinks v')) else 0) = _
  change v' = embed i at he
  rw [he]
  split
  next h =>
    have hi := hsel.mp h
    split
    next _ => rfl
    next hn => exact (hn hi).elim
  next h =>
    have hi := hsel.not.mp h
    split
    next hp => exact (hi hp).elim
    next _ => rfl

/-- The selected carry comparison forgets exactly the two field labels
whose values were fixed to the inherited carry. The original sampler
column, predecessor occurrence, and complete cutoff are preserved. -/
theorem markedInheritedTrimRow_env_of_predecessor (X Y : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainderChange Y (j + 1)
    let pull := D.item5PositiveAddressTransport.marked X Y (j + 1)
    Env (item5RelativeOccurrenceRow A (pull m) F w κ b s s) cap →
    Env (item5PositiveTrimRow (m := m) D (j + 1) F (X.markedInheritedTrimInput Y (j + 1))
      (X.markedInheritedTrimInputTransport Y (j + 1)) w κ b t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A pull h
  let k := j + 1
  let B := X.markedInheritedTrimInput Y k
  let Q := item5NormalizedCarry A (Y.history k).2
  let C := Item5PositiveTrimColumn m (F.1.sourceTrim k)
  let embed (o : Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) Q) :
      Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) B :=
    ⟨o.1, X.markedCarryEmbed Y k ((o.1.input D k).atAnchor 0) o.2⟩
  refine (X.markedCarry_selected_env_of_predecessor Y hX hY j m F w κ b ℓ hκ hb hℓ₀ hℓ hz h).fiber
    embed ?_
  rintro u ⟨c, v⟩
  let r := (c : C).input D k
  let p := r.atAnchor u
  let v' := X.markedInheritedTrimInputTransport Y k m u r v
  by_cases hv : v' ∈ (B p).select F
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (show v' ∈ ((A p).select F).map
      (X.markedCarryEmbed Y k p) from hv)
    let i₀ := (pull m u r).symm i
    have hvi : X.markedCarryEmbed Y k (r.atAnchor 0) i₀ = v := by
      apply (X.markedInheritedTrimInputTransport Y k m u r).injective
      rw [X.markedCarryEmbed_transport Y k m u r i₀]
      change X.markedCarryEmbed Y k p (pull m u r ((pull m u r).symm i)) = v'
      exact (congrArg (X.markedCarryEmbed Y k p) ((pull m u r).apply_symm_apply i)).trans hi
    let o : Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) Q := ⟨c, i₀⟩
    have ho : embed o = ⟨c, v⟩ := congrArg (Sigma.mk c) hvi
    have hrow := X.markedCarry_selected_row_eq Y k m F w κ b t u c i₀
    rw [hvi] at hrow
    exact hrow.trans_le (ENNReal.le_tsum (f := fun o : {o // embed o = ⟨c, v⟩} =>
      item5PositiveTrimRow D k F Q pull w κ b t u o.val) ⟨o, ho⟩)
  · unfold item5PositiveTrimRow
    change ite (v' ∈ (B p).select F) _ 0 ≤ _
    rw [ite_eq_right hv]
    exact zero_le

/-- Sharp inherited marked carry on the original canonical successor
indices and the original cutoff, with only the inherited field label
selected. The full weighted marked induction can add the other
occurrences after this carry has paid its own scale reserve. -/
theorem markedInheritedRemainder_env_of_predecessor (X Y : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainderChange Y (j + 1)
    let T := D.item5PositiveAddressTransport
    let B := X.markedInheritedTrimInput Y (j + 1)
    let R (p : Item5RemainderSlot) := p.trimFamily D (j + 1) B
    Env (item5RelativeOccurrenceRow A (T.marked X Y (j + 1) m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow R (T.marked X Y (j + 2) m) F w κ b t t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A T B R h
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D (j + 1) B
    (fun u => X.translateFieldChange Y (j + 1) u (X.translateRemainder u (j + 1))
      (Y.translateRemainder u (j + 1)) (X.translateRemainderChange Y u (j + 1)))
    F w κ b t (X.markedInheritedTrimRow_env_of_predecessor Y hX hY j m F w κ b ℓ hκ hb hℓ₀ hℓ hz h)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
