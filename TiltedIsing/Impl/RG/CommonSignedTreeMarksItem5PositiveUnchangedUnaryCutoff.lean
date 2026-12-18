-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryForward
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryProbe

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffMap
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Untouched unary columns on the original common cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredUnmarkedAddress Item5RemainderSlot

variable {D : KernelChart}

private abbrev untouchedOriginalIx (X : Item5PrimitivePrefix D) (j m : ℕ) :=
  Σ r : Item5RelativeSourceSlot m, (X.unchangedWickAddresses j true (r.atAnchor 0)).Ix

private noncomputable abbrev untouchedAddress {m : ℕ} (k : Item5PositiveUnaryLabel m)
    (h : ChannelIx k.color.datum.family) :
    Item5UnmarkedFieldAddress (unaryLabelSlot k).degree (unaryLabelSlot k).word :=
  ⟨.inl ⟨k.color, k.degree_eq⟩, unaryAt h (unaryLabelSlot k).word k.centers⟩

private noncomputable abbrev untouchedChild (X : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) :=
  X.untouchedChildren j (unaryLabelSlot k) (untouchedAddress k h)

private noncomputable def untouchedOriginal (X : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (v : (X.untouchedChild j k h).Ix) : untouchedOriginalIx X j m :=
  let I := fieldRowsIx X j (X.addressRemainder j)
  let hp := k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
  ⟨k.parent, ⟨k.parentPermutation, Equiv.cast (congrArg I hp.symm) ⟨untouchedAddress k h, v⟩⟩⟩

private noncomputable abbrev untouchedOriginalRow (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) : Pt → untouchedOriginalIx X j m → ENNReal :=
  item5RelativeOccurrenceRow (X.unchangedWickAddresses j true) (X.unchangedWickTransport j m)
    F w κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1))

private noncomputable abbrev untouchedExteriorRow (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (v : Item5PositiveUnaryExteriorIndex m (X.addressRemainder j)) : ENNReal :=
  (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
    Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
      (X.source j) (X.paired j) (D.item5PositiveAddressTransport.remainder X j m)
      F w κ b (infraredScale D.shell j) u v.1

private theorem exists_untouchedProjection (X : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) :
    ∃ embed : (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix →
        (X.untouchedChild j k h).Ix,
      ∀ (u : Pt) (v : (X.untouchedChild j k h).Ix) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b : ℝ),
        let row := X.untouchedOriginalRow j m F w κ b u (X.untouchedOriginal j k h v)
        row = 0 ∨ ∃ i, v = embed i ∧ row ≤ X.untouchedExteriorRow j m F w κ b u (k.column i) := by
  let r := k.parent
  let d := k.color
  let π := k.parentPermutation
  let p := unaryLabelSlot k
  let a := untouchedAddress k h
  let A := X.addressRemainder j
  let H : Hist j := fun i => X.history i.val
  let R := D.item5PositiveAddressTransport.remainder X j m
  obtain ⟨embed, hforward⟩ := r.exists_untouchedUnary_forward d k.degree_eq π h k.centers
    H (X.source j) (X.paired j) A
  refine ⟨embed, ?_⟩
  intro u v F w κ b row
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hpull : ∀ q : Item5RelativeSourceSlot m, R u q = (X.translateRemainder u j (q.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun p => (A p).Ix) (q.atAnchor_eq_translate_zero u).symm)) := fun _ => rfl
  have hcol := hforward u (X.translateRemainder u j) R hpull v F w κ b s
  have hf : ((r.atAnchor 0).degree.factorial : ENNReal)⁻¹ =
      (d.datum.external.factorial : ENNReal)⁻¹ :=
    congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) k.degree_eq.symm
  have hs (q : ℝ) := X.untouchedProbe_translate_le_child j p u a v F w (r.weight κ b s q u)
  have hzero {x f a b : ENNReal} (hr : x = f * a) (ha : a ≤ b) (hb : b = 0) : x = 0 := by
    rw [hb] at ha
    rw [hr, le_antisymm ha zero_le, mul_zero]
  have hle {x f f' a b c : ENNReal} (hr : x = f * a) (ha : a ≤ b) (hb : b ≤ c)
      (hf : f = f') : x ≤ f' * c := by
    rw [hr, hf]
    exact mul_le_mul_right (ha.trans hb) _
  let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) ⟨a, v⟩
  let probe (scale : ℝ) := X.untouchedProbe j (p.translateSources u) v' F w (r.weight κ b s scale u)
  let f : ENNReal := ((r.atAnchor 0).degree.factorial : ENNReal)⁻¹
  have hrow := X.relativeUnchangedUnaryRow_eq_probe j m r u F w κ b s t π p
    (r.exteriorProbe_atAnchor_zero_slot D π) ⟨a, v⟩
  have hrow' : row = f * probe t := hrow
  have hrow'' : row = f * probe (s / 2) := hrow'.trans (congrArg (fun scale => f * probe scale) ht)
  let a' : Item5UnmarkedFieldAddress p.degree (p.translateSources u).word :=
    ⟨a.1, translateWord u a.2⟩
  let moved := a.2.translateChildAddresses (D := D) u H (X.source j) a.1.datum.mask
    (X.paired j).value (fun i => p.legs (Fin.cast a.1.external_eq i))
    (fun i => p.positions (Fin.cast a.1.external_eq i)) (X.translateRemainder u j) v
  let mass := trimOccurrenceMass (X.untouchedChildren j (p.translateSources u) a') F w
    (r.weight κ b s (s / 2) u) moved
  have hchild : probe (s / 2) ≤ mass := hs (s / 2)
  let column (i : (A (k.predecessor.atAnchor 0)).Ix) :=
    Item5PositiveUnaryColumnIndex.row H (X.source j) (X.paired j) R F w κ b s u (k.column i).1
  have hcol' : mass = 0 ∨ ∃ i, v = embed i ∧ mass ≤ column i := hcol
  rcases hcol' with hz | ⟨i, hv, hi⟩
  · exact Or.inl (hzero hrow'' hchild hz)
  · refine Or.inr ⟨i, hv, ?_⟩
    have hf' := hle hrow'' hchild hi hf
    exact hf'

private theorem untouched_selected_canonical {j : ℕ} {e : SourceWord} (he : e ≠ [])
    (p : Item5RemainderSlot) (F : Item5Cutoff)
    (v : Item5UnmarkedFieldAddress p.degree p.word) (hp : p.word = e)
    (hv : v ∈ untouchedWindow D j p F) :
    ∃ (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = p.degree)
      (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt),
      v = ⟨.inl ⟨d, hd⟩, unaryAt h p.word z⟩ := by
  obtain ⟨hwindow, hsel⟩ := Finset.mem_filter.mp hv
  rcases v with ⟨c, v⟩
  cases c with
  | inr d =>
    have hs : (Item5FieldColor.siblings (.inr d : Item5FieldColor p.degree)) = 0 :=
      of_decide_eq_true hsel
    exact (Nat.succ_ne_zero d.1 hs).elim
  | inl d =>
    let Z := (F.1.lattice j).internalAt (fun i : Fin d.val.datum.external =>
      p.positions (Fin.cast d.property i)) d.val.datum.pairs
    have hm : v ∈ Item5CenteredUnmarkedAddress.window Z (Item5CenteredState.selection D j) :=
      (Finset.mem_sigma.mp hwindow).2
    have hpos : p.word ≠ [] := fun h => he (hp.symm.trans h)
    have hreg (i : Fin 1) : v.2.2.2 i (Finset.mem_univ i) = .regular := by
      have h := ((item5_mem_unmarkedWindow Z _ v).mp hm).2 i
      have hword : subword p.word v.1 i = p.word := @subword_fin_one p.word v.1 i
      rw [hword] at h
      simpa only [Item5CenteredState.selection, hpos, and_false, ite_false, Finset.mem_singleton] using h
    refine ⟨d.val, d.property, v.2.1, v.2.2.1, ?_⟩
    apply congrArg (fun v => (⟨.inl d, v⟩ : Item5UnmarkedFieldAddress p.degree p.word))
    rcases v with ⟨owner, ch, z, comp⟩
    have ho : owner = fun _ => (0 : Fin 1) :=
      funext fun i => @Subsingleton.elim (Fin 1) inferInstance (owner i) 0
    have hc : comp = fun _ _ => .regular := by
      funext i hi
      exact hreg i
    subst owner
    subst comp
    rfl

private theorem untouched_label_heq (p q : Item5RemainderSlot) (hp : p = q)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = p.degree)
    (hd' : d.datum.external = q.degree) (c : ChannelIx d.datum.family)
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    HEq (⟨.inl ⟨d, hd⟩, unaryAt c p.word z⟩ : Item5UnmarkedFieldAddress p.degree p.word)
      (⟨.inl ⟨d, hd'⟩, unaryAt c q.word z⟩ : Item5UnmarkedFieldAddress q.degree q.word) := by
  subst q
  rfl

private theorem untouched_cast_label (X : Item5PrimitivePrefix D) (j : ℕ)
    (p q : Item5RemainderSlot) (h : p = q) (v : fieldRowsIx X j (X.addressRemainder j) p) :
    HEq (Equiv.cast (congrArg (fieldRowsIx X j (X.addressRemainder j)) h) v).1 v.1 := by
  subst q
  rfl

private theorem untouchedOriginal_cover (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (a : untouchedOriginalIx X j m) :
    X.untouchedOriginalRow j m F w κ b u a = 0 ∨
      ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
        (v : (X.untouchedChild j k h).Ix), X.untouchedOriginal j k h v = a := by
  rcases a with ⟨r, π, v⟩
  let q := r.atAnchor 0
  let p := (q.exteriorProbe D π).slot
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  by_cases hs : v.1 ∈ untouchedWindow D j p F
  · right
    have hp := r.exteriorProbe_atAnchor_zero_slot D π
    have hword : p.word = q.word :=
      (congrArg Item5RemainderSlot.word hp :
        p.word = (⟨q.word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩ : Item5RemainderSlot).word)
    have hq : q.word ≠ [] := by
      change (r.atAnchor 0).word ≠ []
      rw [r.atAnchor_zero]
      exact List.cons_ne_nil _ _
    obtain ⟨d, hd, c, z, hv⟩ := untouched_selected_canonical (D := D) hq p F v.1 hword hs
    let he : d.datum.external = r.1 + 2 := hd.trans (congrArg Item5RemainderSlot.degree hp)
    let k : Item5PositiveUnaryLabel m := ⟨d, (finCongr he).permCongr.symm π, r, he, z⟩
    have hπ : k.parentPermutation = π := (finCongr he).permCongr.apply_symm_apply π
    let probe (σ : Equiv.Perm (Fin (r.1 + 2))) := (q.exteriorProbe D σ).slot
    let I := fieldRowsIx X j (X.addressRemainder j)
    let pack (σ : Equiv.Perm (Fin (r.1 + 2))) (i : I (probe σ)) :
        untouchedOriginalIx X j m := ⟨r, ⟨σ, i⟩⟩
    let p' := unaryLabelSlot k
    have hp' : probe k.parentPermutation = p' :=
      k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
    have heq : p = p' := (congrArg probe hπ).symm.trans hp'
    let v' : I p' := Equiv.cast (congrArg I heq) v
    have hv' : v'.1 = untouchedAddress k c := by
      have h₁ := X.untouched_cast_label j p p' heq v
      have h₂ := untouched_label_heq p p' heq d hd he c z
      with_reducible exact eq_of_heq (h₁.trans ((heq_of_eq hv).trans h₂))
    have ht' (σ : Equiv.Perm (Fin (r.1 + 2))) (hs : probe σ = p') (hσ : σ = π) :
        pack σ (Equiv.cast (congrArg I hs.symm) v') = pack π v := by
      subst σ
      exact congrArg (pack π) (cast_back (I := I) heq hs v)
    let B := X.untouchedChildren j p'
    let i := cast (congrArg (fun a => (B a).Ix) hv') v'.2
    refine ⟨k, c, i, ?_⟩
    have hpair := sigma_repack (C := fun a => (B a).Ix) v' (untouchedAddress k c) hv'
    have hcast := congrArg (fun i => pack k.parentPermutation
      (Equiv.cast (congrArg I hp'.symm) i)) hpair
    unfold untouchedOriginal
    with_reducible exact hcast.trans (ht' k.parentPermutation hp' hπ)
  · left
    have hrow := X.relativeUnchangedUnaryRow_eq_probe j m r u F w κ b s t π p rfl v
    have hz := X.untouchedProbe_translate_zero j p u v F w (r.weight κ b s t u) hs
    have hzero {x f a : ENNReal} (h : x = f * a) (hz : a = 0) : x = 0 := by
      rw [h, hz, mul_zero]
    let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) v
    have hrow' : X.untouchedOriginalRow j m F w κ b u ⟨r, ⟨π, v⟩⟩ =
        ((r.atAnchor 0).degree.factorial : ENNReal)⁻¹ *
          X.untouchedProbe j (p.translateSources u) v' F w (r.weight κ b s t u) := hrow
    exact hzero hrow' hz

/-- Assign each exterior column to at most one original untouched unary
occurrence, and bound every row by its fibre on the given cutoff.
The map works at every absolute anchor. -/
theorem exists_unchangedWickUnary_fibre_bound
    (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) :
    let A := X.unchangedWickAddresses j true
    let R := X.addressRemainder j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    ∃ map : Item5PositiveUnaryExteriorIndex m R →
        Option (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      ∀ u a, item5RelativeOccurrenceRow A (X.unchangedWickTransport j m) F w κ b s
          (infraredScale D.shell (j + 1)) u a ≤
        ∑' v : {v // map v = some a}, (v.val.1.1.datum.external.factorial : ENNReal)⁻¹ *
          Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
            (X.source j) (X.paired j) (T.remainder X j m) F w κ b s u v.val.1 := by
  intro A R T s
  let embed := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_untouchedProjection j k h).choose
  have hEmbed := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_untouchedProjection j k h).choose_spec
  let rel (c : Item5PositiveUnaryExteriorIndex m R) (a : untouchedOriginalIx X j m) : Prop :=
    ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
      (i : (R (k.predecessor.atAnchor 0)).Ix),
      k.column i = c ∧ X.untouchedOriginal j k h (embed k h i) = a
  have unique : ∀ {c a b}, rel c a → rel c b → a = b := by
    rintro c a b ⟨k, h, i, hc, ha⟩ ⟨k', h', i', hc', hb⟩
    have hki : (⟨k, i⟩ : Σ l : Item5PositiveUnaryLabel m, (R (l.predecessor.atAnchor 0)).Ix) =
        ⟨k', i'⟩ :=
      Item5PositiveUnaryLabel.column_injective (hc.trans hc'.symm)
    have hk := (Sigma.mk.inj hki).1
    subst k'
    have hi := eq_of_heq (Sigma.mk.inj hki).2
    subst i'
    have hh : h = h' := (unaryChannel_subsingleton _).allEq _ _
    subst h'
    exact ha.symm.trans hb
  apply exists_fibre_bound_of_relation rel (X.untouchedOriginalRow j m F w κ b)
    (X.untouchedExteriorRow j m F w κ b) unique
  intro u a
  rcases X.untouchedOriginal_cover j m F w κ b u a with hz | ⟨k, h, v, rfl⟩
  · exact Or.inl hz
  · rcases hEmbed k h u v F w κ b with hz | ⟨i, hv, hi⟩
    · exact Or.inl hz
    · exact Or.inr ⟨k.column i, ⟨k, h, i, rfl, congrArg (X.untouchedOriginal j k h) hv.symm⟩, hi⟩

/-- The forward column count controls the entire untouched unary
envelope on the original cutoff. The weight is arbitrary, so the same
bound applies to both tag choices, including a zero tagged cap. -/
theorem unchangedWickUnary_env_of_shellControl
    (X : Item5PrimitivePrefix D) (j m : ℕ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {g : JetKernelOneStepPairingData D.p}
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hz : 1 + (X.history j).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    {cap : ENNReal} :
    let R := X.addressRemainder j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    Env (item5RelativeOccurrenceRow R (T.remainder X j m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow (m := m) (X.unchangedWickAddresses j true)
      (X.unchangedWickTransport j m) F w κ b s (infraredScale D.shell (j + 1)))
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        cap) := by
  intro R T s h
  let H : Hist j := fun k => X.history k.val
  have S' : JetKernelTreeShellControl (X.paired j) κ s
      (‖1 + KernelChart.z H‖ * c₁) (‖1 + KernelChart.z H‖ * cΓ) := by
    rw [hp]
    exact rescalePairing_shellControl S (1 + (X.history j).2) ‖1 + (X.history j).2‖
      (norm_pos_iff.mpr hz) le_rfl
  have hf := Item5PositiveUnaryColumnIndex.env_of_predecessor H (X.source j) S'
    hκ hb hz hreserve (T.remainder X j m) F w h
  obtain ⟨map, hm⟩ := X.exists_unchangedWickUnary_fibre_bound j m F w κ b
  exact Env.of_partialFibres (item5_positiveUnaryExterior_env hf) map hm

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
