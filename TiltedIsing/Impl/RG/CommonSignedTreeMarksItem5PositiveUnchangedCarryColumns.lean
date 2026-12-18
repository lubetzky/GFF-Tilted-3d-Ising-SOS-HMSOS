-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCarrySupport
import Mathlib.Tactic

/-! # Untouched carry on the original successor indices -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The untouched normalized remainder carry keeps the sharp dyadic gain
on the original selected trim columns. Its cutoff and all segment and
tag weights are those of the predecessor. -/
private theorem carry_selected_env_of_predecessor (X : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(X.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainder (j + 1)
    let pull := D.item5PositiveAddressTransport.remainder X (j + 1)
    Env (item5RelativeOccurrenceRow A (pull m) F w κ b s s) cap →
    Env (item5PositiveTrimRow (m := m) D (j + 1) F
      (item5NormalizedCarry A (X.history (j + 1)).2) pull w κ b t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A pull h
  rw [show t = s / 2 from infraredScale_succ D.shell (j + 1)]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  exact item5PositiveTrimCarryRow_env_of_support D (j + 1) F A pull w κ b s ℓ
    (X.history (j + 1)).2 hκ hb hs hℓ₀ hℓ hz
    (fun u r i hi => item5RelativeOccurrenceRow_eq_zero_of_not_carrySupport A pull F w
      (fun e es n l x he => X.addressRemainder_positive_cutoffMass_eq_zero_of_odd
        hX (j + 1) e es n l x he F w)
      (fun e l x => X.addressRemainder_bilinear_zeroJet_mass_eq_zero j F e l x w)
      κ b s s u r i hi) h

/-- The original carry label and its normalized predecessor. Both enclosing
labels are retained, even if their physical field positions coincide
with positions at other labels. -/
def carryEmbed (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) :
    (X.addressRemainder j p).Ix ↪ (X.addressField j p (X.addressRemainder j)).Ix where
  toFun i := ⟨false, .inl (), i⟩
  inj' := by
    intro i v h
    exact (Sigma.mk.inj_iff.mp (Sigma.mk.inj_iff.mp h).2.eq).2.eq

/-- Retain exactly the untouched normalized predecessor carry of the original trim
input. Every coefficient and occurrence address is unchanged. -/
noncomputable def inheritedCarryTrimInput (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Item5AddressFamily :=
  { X.addressField j p (X.addressRemainder j) with
    select := fun F => ((X.addressRemainder j p).select F).map (X.carryEmbed j p) }

/-- The embedded predecessor has the same selection in the original
field, since the two enclosing label windows are complete. -/
theorem carryEmbed_mem_select (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) (i : (X.addressRemainder j p).Ix) :
    X.carryEmbed j p i ∈ (X.addressField j p (X.addressRemainder j)).select F ↔
      i ∈ (X.addressRemainder j p).select F := by
  let H : Hist j := fun k => X.history k.val
  let A := X.addressRemainder j
  let B : Bool → Item5AddressFamily
    | false => Item5CarryPart.addressFamily (D := D) H (X.source j) p A
    | true => X.addressFieldRows j p A
  change (⟨false, .inl (), i⟩ : Σ k, (B k).Ix) ∈
    (Finset.univ : Finset Bool).sigma (fun k => (B k).select F) ↔ _
  rw [Finset.mem_sigma, and_iff_right (Finset.mem_univ false)]
  let C : Item5CarryPart → Item5AddressFamily
    | .inl _ => (A p).scale ((1 + KernelChart.z H)⁻¹ ^ (p.degree / 2))
    | .inr _ =>
      let V := Item5AddressFamily.single ((Item5CenteredState.localState D).prepared H (X.source j)
        p.word p.degree p.legs p.positions)
      if p.word = [] ∧ j ≠ 0 then V.atOrdinaryEndpoint (some j) else V
  change (⟨.inl (), i⟩ : Σ k, (C k).Ix) ∈
    (Finset.univ : Finset Item5CarryPart).sigma (fun k => (C k).select F) ↔ _
  constructor
  · intro hi
    exact (Finset.mem_sigma.mp hi).2
  · intro hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hi⟩

/-- The carry selection is a subfamily of the original field cutoff. -/
theorem inheritedCarryTrimInput_select_subset (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) :
    (X.inheritedCarryTrimInput j p).select F ⊆ (X.addressField j p (X.addressRemainder j)).select F := by
  intro v hv
  change v ∈ ((X.addressRemainder j p).select F).map (X.carryEmbed j p) at hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
  exact (X.carryEmbed_mem_select j p F i).mpr hi

/-- The inherited restriction uses the original relative transport of
the untouched carry and Wick occurrence labels. -/
noncomputable def inheritedCarryTrimInputTransport (X : Item5PrimitivePrefix D)
    (j : ℕ) : Item5RelativeOccurrenceTransport (X.inheritedCarryTrimInput j) :=
  fun _ u r => (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun p => (X.inheritedCarryTrimInput j p).Ix)
      (r.atAnchor_eq_translate_zero u).symm))

private theorem carryEmbed_cast (X : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q) (i : (X.addressRemainder j p).Ix) :
    Equiv.cast (congrArg (fun s => (X.addressField j s (X.addressRemainder j)).Ix) h)
      (X.carryEmbed j p i) =
      X.carryEmbed j q
        (Equiv.cast (congrArg (fun s => (X.addressRemainder j s).Ix) h) i) := by
  subst q
  rfl

private theorem carryEmbed_transport (X : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m) (v : (X.addressRemainder j (r.atAnchor 0)).Ix) :
    X.inheritedCarryTrimInputTransport j m u r (X.carryEmbed j (r.atAnchor 0) v) =
      X.carryEmbed j (r.atAnchor u) (D.item5PositiveAddressTransport.remainder X j m u r v) := by
  let p := r.atAnchor 0
  let h := X.translateField j u (X.translateRemainder u j)
  have he : h p (X.carryEmbed j p v) =
      X.carryEmbed j (p.translateSources u) (X.translateRemainder u j p v) := by
    rfl
  change Equiv.cast (congrArg (fun s => (X.addressField j s (X.addressRemainder j)).Ix)
    (r.atAnchor_eq_translate_zero u).symm) (h p (X.carryEmbed j p v)) = _
  rw [he, X.carryEmbed_cast j (r.atAnchor_eq_translate_zero u).symm]
  rfl

private theorem carry_selected_row_eq (X : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) (c : Item5PositiveTrimColumn m (F.1.sourceTrim j))
    (v : (X.addressRemainder j ((c.input D j).atAnchor 0)).Ix) :
    item5PositiveTrimRow D j F (X.inheritedCarryTrimInput j)
      (X.inheritedCarryTrimInputTransport j) w κ b t u
      ⟨c, X.carryEmbed j ((c.input D j).atAnchor 0) v⟩ =
    item5PositiveTrimRow D j F (item5NormalizedCarry (X.addressRemainder j) (X.history j).2)
      (D.item5PositiveAddressTransport.remainder X j) w κ b t u ⟨c, v⟩ := by
  let r := c.input D j
  let p := r.atAnchor u
  let A := X.addressRemainder j
  let B := X.inheritedCarryTrimInput j
  let embed := X.carryEmbed j p
  let i := D.item5PositiveAddressTransport.remainder X j m u r v
  let P := (c.1.relativeTrimProbe D j c.2.val).weight
  let W := c.1.weight κ b t t u
  have he := X.carryEmbed_transport j m u r v
  have hsel : embed i ∈ (B p).select F ↔ i ∈ (A p).select F := by
    change embed i ∈ ((A p).select F).map embed ↔ _
    exact Finset.mem_map' embed
  let v' := X.inheritedCarryTrimInputTransport j m u r (X.carryEmbed j (r.atAnchor 0) v)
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
theorem inheritedCarryTrimRow_env_of_predecessor (X : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(X.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainder (j + 1)
    let pull := D.item5PositiveAddressTransport.remainder X (j + 1)
    Env (item5RelativeOccurrenceRow A (pull m) F w κ b s s) cap →
    Env (item5PositiveTrimRow (m := m) D (j + 1) F (X.inheritedCarryTrimInput (j + 1))
      (X.inheritedCarryTrimInputTransport (j + 1)) w κ b t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A pull h
  let k := j + 1
  let B := X.inheritedCarryTrimInput k
  let Q := item5NormalizedCarry A (X.history k).2
  let C := Item5PositiveTrimColumn m (F.1.sourceTrim k)
  let embed (o : Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) Q) :
      Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) B :=
    ⟨o.1, X.carryEmbed k ((o.1.input D k).atAnchor 0) o.2⟩
  refine (X.carry_selected_env_of_predecessor hX j m F w κ b ℓ hκ hb hℓ₀ hℓ hz h).fiber
    embed ?_
  rintro u ⟨c, v⟩
  let r := (c : C).input D k
  let p := r.atAnchor u
  let v' := X.inheritedCarryTrimInputTransport k m u r v
  by_cases hv : v' ∈ (B p).select F
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (show v' ∈ ((A p).select F).map
      (X.carryEmbed k p) from hv)
    let i₀ := (pull m u r).symm i
    have hvi : X.carryEmbed k (r.atAnchor 0) i₀ = v := by
      apply (X.inheritedCarryTrimInputTransport k m u r).injective
      rw [X.carryEmbed_transport k m u r i₀]
      change X.carryEmbed k p (pull m u r ((pull m u r).symm i)) = v'
      exact (congrArg (X.carryEmbed k p) ((pull m u r).apply_symm_apply i)).trans hi
    let o : Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) Q := ⟨c, i₀⟩
    have ho : embed o = ⟨c, v⟩ := congrArg (Sigma.mk c) hvi
    have hrow := X.carry_selected_row_eq k m F w κ b t u c i₀
    rw [hvi] at hrow
    exact hrow.trans_le (ENNReal.le_tsum (f := fun o : {o // embed o = ⟨c, v⟩} =>
      item5PositiveTrimRow D k F Q pull w κ b t u o.val) ⟨o, ho⟩)
  · unfold item5PositiveTrimRow
    change ite (v' ∈ (B p).select F) _ 0 ≤ _
    rw [ite_eq_right hv]
    exact zero_le

/-- Sharp untouched carry on the original canonical successor
indices and the original cutoff, with only the inherited field label
selected. The untouched induction can add the other
occurrences after this carry has paid its own scale reserve. -/
theorem inheritedCarryRemainder_env_of_predecessor (X : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(X.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainder (j + 1)
    let T := D.item5PositiveAddressTransport
    let B := X.inheritedCarryTrimInput (j + 1)
    let R (p : Item5RemainderSlot) := p.trimFamily D (j + 1) B
    Env (item5RelativeOccurrenceRow A (T.remainder X (j + 1) m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow R (T.remainder X (j + 2) m) F w κ b t t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A T B R h
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D (j + 1) B
    (fun u => X.translateField (j + 1) u (X.translateRemainder u (j + 1)))
    F w κ b t (X.inheritedCarryTrimRow_env_of_predecessor hX j m F w κ b ℓ hκ hb hℓ₀ hℓ hz h)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
