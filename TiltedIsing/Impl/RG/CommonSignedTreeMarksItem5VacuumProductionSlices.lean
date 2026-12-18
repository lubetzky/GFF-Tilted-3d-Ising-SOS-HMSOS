-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRawSummable
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionEnvelopeAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarExhaustion

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawPreparedSummability
import Mathlib.Tactic

/-! # Absolute child slices for positive-source vacuum colors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem subword_ownerAt_ne_nil {r : ℕ} (f : SourceWord)
    (owner : Fin f.length → Fin r) (k : Fin f.length) :
    subword f owner (owner k) ≠ [] := by
  intro h
  rw [subword, List.filterMap_eq_nil_iff] at h
  have hk : (owner k, f.get k) ∈ List.ofFn (fun i => (owner i, f.get i)) :=
    List.mem_ofFn.mpr ⟨k, rfl⟩
  have hnone := h _ hk
  simp at hnone

/-- Summability on the original complete labels of a vacuum color with
the ordered source allocation and its selected prepared components. -/
@[expose] def VacuumComponentsSummable {D : KernelChart} (B : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) (d : Item5VacuumColor) : Prop :=
  let c := d.2
  let f : SourceWord := e.1 :: e.2
  let H : Hist j := fun i => B.history i.val
  let V := B.centeredProductionState j
  ∀ owner (h : ChannelIx c.family) (α : Fin _ → JetLeg)
    (a : (i : Fin (d.1 + 1)) → i ∈ Finset.univ → Item5InputComponent),
    a ∈ Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i)) →
    Summable (item5RawWickLabelRow h c.mask
      (fun i => ((V.component H (B.source j) (subword f owner i)
        (a i (Finset.mem_univ i))).displacedRaw D.p))
      (B.paired j).value α (fun i => (Fin.cast c.vacuum i).elim0))

/-- Production vacuum colors retain the absolute pivot of a child carrying
the first source occurrence of the ordered allocation. Its coefficients
sum over that pivot, while all other children use relative majorants. -/
theorem vacuumComponentsSummable_of_childSlices
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    (d : Item5VacuumColor) {κ s c₁ cΓ R : ℝ}
    (S : SineBranchShellControl (B.paired j) κ s c₁ cΓ R) (hκ : 0 ≤ κ) :
    let c := d.2
    let f : SourceWord := e.1 :: e.2
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    let value (owner : Fin f.length → Fin (d.1 + 1)) (i : Fin (d.1 + 1))
        (a : Item5InputComponent) :=
      ((V.component H (B.source j) (subword f owner i) a).displacedRaw D.p)
    (∀ owner i a pivot,
      a ∈ Item5CenteredState.selection D j (subword f owner i) →
        Item5FieldSliceMajorized (value owner i a) (c.family.words i).length pivot) →
    (∀ owner i a, subword f owner i ≠ [] →
      a ∈ Item5CenteredState.selection D j (subword f owner i) →
        Summable (fun z : Fin (c.family.words i).length → JetLeg × Pt =>
          ‖value owner i a _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖)) →
    B.VacuumComponentsSummable j e d := by
  intro c f H V value hRelative hAbsolute
  unfold VacuumComponentsSummable
  dsimp only
  intro owner h α b hb
  let root := owner ⟨0, by simp⟩
  let pivot (i : Fin (d.1 + 1)) : Fin (c.family.words i).length :=
    ⟨0, by rw [c.length]; omega⟩
  let K (i : Fin (d.1 + 1)) := value owner i (b i (Finset.mem_univ i))
  have hm (i : Fin (d.1 + 1)) :
      b i (Finset.mem_univ i) ∈ Item5CenteredState.selection D j (subword f owner i) :=
    Finset.mem_pi.mp hb i (Finset.mem_univ i)
  have hs (i : Fin (d.1 + 1)) : Item5FieldSliceMajorized (K i) _ (pivot i) :=
    hRelative owner i _ (pivot i) (hm i)
  let A (i : Fin (d.1 + 1)) := Classical.choose (hs i)
  have hA (i : Fin (d.1 + 1)) := Classical.choose_spec (hs i)
  have hRoot := hAbsolute owner root _ (subword_ownerAt_ne_nil f owner _) (hm root)
  exact item5_rawWickLabel_summable_of_absoluteRoot S hκ c.family h c.mask K α
    (fun i => (Fin.cast c.vacuum i).elim0) root pivot A
    (fun i => (hA i).2.1) (fun i => (hA i).1) (fun i _ => (hA i).2.2) hRoot

/-- The positive predecessor envelope at the actual allocated order
makes a selected vacuum child summable in absolute coordinates. -/
private theorem vacuum_positiveChild_summable_of_remainderEnvelopes
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (f : SourceWord) (hf : f ≠ [])
    (a : Item5InputComponent) (ha : a ∈ Item5CenteredState.selection D j f)
    {n : ℕ} {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {cap : ENNReal} (hC : cap < ⊤)
    (hE : Env (fun u (r : Item5RelativeSourceSlot (f.length - 1)) =>
      let p := r.atAnchor u
      let s := infraredScale D.shell j
      r.weight κ b s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) cap) :
    Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
      ‖((B.centeredProductionState j).component (fun i : Fin (j + 1) => B.history i.val)
        (B.source j) f a).displacedRaw D.p (n + 2) (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
  let m := f.length - 1
  have hlen : m + 1 = f.length := by
    have h := List.length_pos_iff.mpr hf
    dsimp only [m]
    omega
  let e (k : Fin (m + 1)) := f.get (Fin.cast hlen k)
  have he : List.ofFn e = f :=
    (List.ofFn_congr hlen.symm f.get).symm.trans (List.ofFn_get f)
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  let V := B.centeredProductionState j
  let H : Hist j := fun i => B.history i.val
  have h := V.summable_positiveComponent_of_envelope (n := n) H (B.source j) e a
    (he.symm ▸ ha) κ b (infraredScale D.shell j) (infraredScale D.shell j) hκ hb hs hC hE
  rw [he] at h
  exact h

/-- Use the ordinary joined remainder norm and the finite positive
predecessor envelopes at the original allocated subwords to justify
the signed production vacuum regrouping, at each color and label. -/
theorem vacuumComponentsSummable_sine_of_remainderEnvelopes
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0) (hD : D.loc = .sine)
    (e : PosWord) (d : Item5VacuumColor) {κ b c₁ cΓ R : ℝ}
    (S : SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      let s := infraredScale D.shell j
      r.weight κ b s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) (C m)) :
    B.VacuumComponentsSummable j e d := by
  let c := d.2
  let f : SourceWord := e.1 :: e.2
  let H : Hist j := fun i => B.history i.val
  let V := B.centeredProductionState j
  let U (w : SourceWord) (a : Item5InputComponent) := (V.component H (B.source j) w a).displacedRaw D.p
  have hpos (owner : Fin f.length → Fin (d.1 + 1)) (i : Fin (d.1 + 1))
      (a : Item5InputComponent) (hne : subword f owner i ≠ [])
      (ha : a ∈ Item5CenteredState.selection D j (subword f owner i)) :
      Summable (fun z : Fin (c.family.words i).length → JetLeg × Pt =>
        ‖U (subword f owner i) a _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
    let w := subword f owner i
    have hle : w.length ≤ f.length := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    have hw : 0 < w.length := List.length_pos_iff.mpr hne
    have hm : w.length - 1 < f.length := by omega
    rw [c.length]
    exact vacuum_positiveChild_summable_of_remainderEnvelopes B j w hne a ha hκ hb
      (hC _ hm) (hE _ hm)
  refine B.vacuumComponentsSummable_of_childSlices j e d S hκ ?_ hpos
  intro owner i a pivot ha
  change Item5FieldSliceMajorized (U (subword f owner i) a) (c.family.words i).length pivot
  by_cases he : subword f owner i = []
  · have hdegree : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
    rw [he]
    exact V.sineEmptyFieldSlice_of_joinedNorm H (B.source j) hD hj a hdegree pivot hκ hb hO
  · exact item5FieldSliceMajorized_of_summable _ _ pivot (hpos owner i a he ha)

/-- Regroup a production vacuum contraction at one ordered allocation
into complete signed sine fibres at every label and every selected
component. The same absolute root translation is retained in the sum. -/
theorem vacuumPreparedContraction_eq_centered_of_componentSummability
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord) (d : Item5VacuumColor)
    [Nontrivial (Fin (d.1 + 1))] (hs : B.VacuumComponentsSummable j e d)
    (owner : Fin (e.1 :: e.2).length → Fin (d.1 + 1)) :
    let c := d.2
    let f : SourceWord := e.1 :: e.2
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    let g := (B.paired j).value
    let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
    let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
    let S := Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i))
    let U (a : (i : Fin (d.1 + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (d.1 + 1)) :=
      V.component H (B.source j) (subword f owner i) (a i (Finset.mem_univ i))
    let K (i : Fin (d.1 + 1)) := B.sourcePrepared j (subword f owner i)
    let pivot (i : Fin (d.1 + 1)) : Fin (c.family.words i).length :=
      ⟨0, by rw [c.length]; omega⟩
    jetKernelOneStepContraction c.family g (sourceRGRawMaskedInput c.family c.mask K) l x =
      ∑ h : ChannelIx c.family,
        ∑ α ∈ Finset.univ.filter (fun α => ∀ i, α (Fin.natAdd _ i) = l i),
          ∑ a ∈ S, item5CenteredWickLabelSum h c.mask (U a) g (owner 0) pivot α x := by
  intro c f H V g l x S U K pivot
  have heven (i : Fin (d.1 + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  have hpre : K = fun i => V.prepared H (B.source j) (subword f owner i) := by
    unfold K
    rw [B.centeredProductionState_prepared j]
  rw [hpre]
  refine V.preparedContraction_eq_sum_centered_of_summable H (B.source j) f owner
    c.family heven c.mask g (owner 0) pivot l x ?_ ?_
  · intro h α _
    exact V.summable_rawPreparedLabel_of_components H (B.source j) f owner c.family h
      c.mask g α x (fun a ha => hs owner h α a ha)
  · intro h α _ a ha
    exact hs owner h α a ha

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
