-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeExterior

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickEnvelopeRows
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeCovariance
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow

/-! # The global positive unary comparison on the original cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem exists_fibre_bound_of_relation {P I J : Type}
    (f : I → J → Prop) (row : P → J → ENNReal) (column : P → I → ENNReal)
    (unique : ∀ {i a b}, f i a → f i b → a = b)
    (cover : ∀ u a, row u a = 0 ∨ ∃ i, f i a ∧ row u a ≤ column u i) :
    ∃ map : I → Option J, ∀ u a, row u a ≤ ∑' i : {i // map i = some a}, column u i.val := by
  classical
  let map (i : I) := if h : ∃ a, f i a then some h.choose else none
  refine ⟨map, fun u a => ?_⟩
  rcases cover u a with hz | ⟨i, hi, hrow⟩
  · rw [hz]
    exact zero_le
  · have hex : ∃ b, f i b := ⟨a, hi⟩
    have hm : map i = some a := by
      rw [show map i = some hex.choose from dite_eq_left hex, unique hex.choose_spec hi]
    exact hrow.trans (ENNReal.le_tsum (f := fun v : {v // map v = some a} => column u v.val) ⟨i, hm⟩)

namespace Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

private abbrev unaryOriginalIx (X Y : Item5PrimitivePrefix D) (j m : ℕ) :=
  Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (r.atAnchor 0)).Ix

private abbrev unaryProbeIx (X Y : Item5PrimitivePrefix D) (j : ℕ) :=
  fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)

private noncomputable abbrev unaryLabelSlot {m : ℕ} (k : Item5PositiveUnaryLabel m) : Item5RemainderSlot :=
  ⟨(k.parent.atAnchor 0).word, k.parent.1 + 2,
    k.parent.2.2 ∘ k.parentPermutation, k.parent.2.1.1 ∘ k.parentPermutation⟩

private noncomputable abbrev unaryLabelAddress {m : ℕ} (k : Item5PositiveUnaryLabel m)
    (h : ChannelIx k.color.datum.family) :
    Item5FieldRootAddress (unaryLabelSlot k).degree (unaryLabelSlot k).word :=
  ⟨.inl ⟨k.color, k.degree_eq⟩, sourceUnaryAt h (unaryLabelSlot k).word k.centers⟩

private abbrev unaryLabelChild (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) :=
  fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) (unaryLabelSlot k) (unaryLabelAddress k h)

private noncomputable def unaryOriginal (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (v : unaryLabelChild X Y j k h) : unaryOriginalIx X Y j m :=
  let hp := k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
  let iv : unaryProbeIx X Y j (unaryLabelSlot k) := ⟨unaryLabelAddress k h, v⟩
  ⟨k.parent, ⟨k.parentPermutation, Equiv.cast (congrArg (unaryProbeIx X Y j) hp.symm) iv⟩⟩

private noncomputable abbrev unaryOriginalRow (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) : Pt → unaryOriginalIx X Y j m → ENNReal :=
  item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
    (D.item5PositiveAddressTransport.wick X Y j true m) F w κ b
    (infraredScale D.shell j) (infraredScale D.shell (j + 1))

private noncomputable abbrev unaryExteriorRow (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (v : Item5PositiveUnaryExteriorIndex m (X.addressRemainderChange Y j)) :
    ENNReal :=
  (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
    Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
      (X.source j) (X.paired j) (D.item5PositiveAddressTransport.marked X Y j m)
      F w κ b (infraredScale D.shell j) u v.1

private theorem exists_unaryProjection_of_current
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) :
    ∃ out : unaryLabelChild X Y j k h → Option ((X.addressRemainderChange Y j)
        (k.predecessor.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (v : unaryLabelChild X Y j k h) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b : ℝ),
        unaryOriginalRow X Y j m F w κ b u (unaryOriginal X Y j k h v) ≤
          (k.color.datum.external.factorial : ENNReal)⁻¹ *
          (out v).elim 0 (fun i =>
            Item5PositiveUnaryColumnIndex.row (j := j) (fun l => X.history l.val)
              (X.source j) (X.paired j) (D.item5PositiveAddressTransport.marked X Y j m)
              F w κ b (infraredScale D.shell j) u (k.column i).1) := by
  exact X.exists_relativeWickUnaryRow_le_forward_of_current Y j m k.parent k.color
    k.degree_eq k.parentPermutation h k.centers hh hΓ hg

private theorem unaryLabel_heq (p q : Item5RemainderSlot) (hp : p = q)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = p.degree)
    (hd' : d.datum.external = q.degree) (c : ChannelIx d.datum.family)
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    HEq (⟨.inl ⟨d, hd⟩, sourceUnaryAt c p.word z⟩ : Item5FieldRootAddress p.degree p.word)
      (⟨.inl ⟨d, hd'⟩, sourceUnaryAt c q.word z⟩ : Item5FieldRootAddress q.degree q.word) := by
  subst q
  rfl

private theorem castLabel_fst (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p q : Item5RemainderSlot) (h : p = q) (i : unaryProbeIx X Y j p) :
    HEq (Equiv.cast (congrArg (unaryProbeIx X Y j) h) i).1 i.1 := by
  subst q
  rfl

private theorem sigma_repack {I : Type} {C : I → Type} (i : Sigma C) (a : I)
    (h : i.1 = a) : (⟨a, cast (congrArg C h) i.2⟩ : Sigma C) = i := by
  subst a
  cases i
  rfl

private theorem cast_back {I : Item5RemainderSlot → Type} {p q : Item5RemainderSlot}
    (h h' : p = q) (v : I p) :
    Equiv.cast (congrArg I h'.symm) (Equiv.cast (congrArg I h) v) = v := by
  subst q
  rfl

private theorem unaryOriginal_cover_of_current
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (a : unaryOriginalIx X Y j m) :
    unaryOriginalRow X Y j m F w κ b u a = 0 ∨
      ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
        (v : unaryLabelChild X Y j k h), unaryOriginal X Y j k h v = a := by
  classical
  rcases a with ⟨r, π, v⟩
  let q := r.atAnchor 0
  let p := (q.exteriorProbe D π).slot
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  have hrow := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m true r u F w κ b s t π v
  by_cases hs : v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
      (fun i => decide (i.1.siblings = 0) = true)
  · rcases hmark : v.1.2.2.2.2.2 with k | k
    · right
      have hp := r.exteriorProbe_atAnchor_zero_slot D π
      have hword : p.word = q.word :=
        (congrArg Item5RemainderSlot.word hp :
          p.word = (⟨q.word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩ : Item5RemainderSlot).word)
      have hq : q.word ≠ [] := by
        change (r.atAnchor 0).word ≠ []
        rw [r.atAnchor_zero]
        exact List.cons_ne_nil _ _
      have hne : p.word ≠ [] := fun hn => hq (hword.symm.trans hn)
      obtain ⟨d, hd, c, z, hv⟩ :=
        Item5FieldRootAddress.exists_canonicalUnary_of_selected_inherited hne
          (F.1.lattice j) p.positions v.1 hs ⟨k, hmark⟩
      let he : d.datum.external = r.1 + 2 := hd.trans (congrArg Item5RemainderSlot.degree hp)
      let label : Item5PositiveUnaryLabel m :=
        ⟨d, (finCongr he).permCongr.symm π, r, he, z⟩
      have hπ : label.parentPermutation = π := (finCongr he).permCongr.apply_symm_apply π
      let probe (σ : Equiv.Perm (Fin (r.1 + 2))) := (q.exteriorProbe D σ).slot
      let pack (σ : Equiv.Perm (Fin (r.1 + 2))) (i : unaryProbeIx X Y j (probe σ)) :
          unaryOriginalIx X Y j m := ⟨r, ⟨σ, i⟩⟩
      let I := unaryProbeIx X Y j
      let p' := unaryLabelSlot label
      have hp' : probe label.parentPermutation = p' :=
        label.parent.exteriorProbe_atAnchor_zero_slot D label.parentPermutation
      have heq : p = p' := (congrArg probe hπ).symm.trans hp'
      let B (a : Item5FieldRootAddress p'.degree p'.word) :=
        fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j) p' a
      let v' : Sigma B := Equiv.cast (congrArg I heq) v
      have hv' : v'.1 = unaryLabelAddress label c := by
        have h₁ := X.castLabel_fst Y j p p' heq v
        have h₂ := unaryLabel_heq p p' heq d hd he c z
        with_reducible exact eq_of_heq (h₁.trans ((heq_of_eq hv).trans h₂))
      have ht (σ : Equiv.Perm (Fin (r.1 + 2))) (hs : probe σ = p')
          (hσ : σ = π) :
          pack σ (Equiv.cast (congrArg I hs.symm) v') = pack π v := by
        subst σ
        exact congrArg (pack π) (cast_back (I := I) heq hs v)
      let i : B (unaryLabelAddress label c) := cast (congrArg B hv') v'.2
      refine ⟨label, c, i, ?_⟩
      have hpair := sigma_repack (C := B) v' (unaryLabelAddress label c) hv'
      have hcast := congrArg (fun i => pack label.parentPermutation
        (Equiv.cast (congrArg I hp'.symm) i)) hpair
      unfold unaryOriginal
      with_reducible exact hcast.trans (ht label.parentPermutation hp' hπ)
    · left
      have hz := X.sourceWickProbeMass_translate_eq_zero_of_covariance_of_current
        Y j u p hh hΓ hg v ⟨k, hmark⟩ F w (r.weight κ b s t u)
      exact hrow.trans (by rw [hz, mul_zero])
  · left
    have hz := X.sourceWickProbeMass_translate_eq_zero_of_not_mem Y F j true u p v hs w
      (r.weight κ b s t u)
    exact hrow.trans (by rw [hz, mul_zero])

/-- Each exterior column is assigned to at most one original occurrence.
On the actual common cutoff every original unary row is bounded by its
fibre, uniformly over absolute anchors and for every segment and tag weight. -/
theorem exists_sourceWickUnary_fibre_bound_of_current
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) :
    let A := X.sourceWickAddresses Y j true
    let R := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    ∃ map : Item5PositiveUnaryExteriorIndex m R →
        Option (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      ∀ u a, item5RelativeOccurrenceRow A (T.wick X Y j true m) F w κ b s
          (infraredScale D.shell (j + 1)) u a ≤
        ∑' v : {v // map v = some a}, (v.val.1.1.datum.external.factorial : ENNReal)⁻¹ *
          Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
            (X.source j) (X.paired j) (T.marked X Y j m) F w κ b s u v.val.1 := by
  classical
  intro A R T s
  let pr := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_unaryProjection_of_current Y j hh hΓ hg k h).choose
  have hpr := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_unaryProjection_of_current Y j hh hΓ hg k h).choose_spec
  let rel (c : Item5PositiveUnaryExteriorIndex m R) (a : unaryOriginalIx X Y j m) : Prop :=
    ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
      (v : unaryLabelChild X Y j k h) (i : (R (k.predecessor.atAnchor 0)).Ix),
      k.column i = c ∧ pr k h v = some i ∧ unaryOriginal X Y j k h v = a
  have unique : ∀ {c a b}, rel c a → rel c b → a = b := by
    rintro c a b ⟨k, h, v, i, hcol, hv, ha⟩ ⟨k', h', v', i', hcol', hv', hb⟩
    have hki : (⟨k, i⟩ : Σ l : Item5PositiveUnaryLabel m, (R (l.predecessor.atAnchor 0)).Ix) =
        ⟨k', i'⟩ :=
      Item5PositiveUnaryLabel.column_injective (hcol.trans hcol'.symm)
    have hk := (Sigma.mk.inj hki).1
    subst k'
    have hi := eq_of_heq (Sigma.mk.inj hki).2
    subst i'
    have hc : h = h' := (unaryChannel_subsingleton _).allEq _ _
    subst h'
    obtain ⟨v₀, _, huv⟩ := (hpr k h).1 i
    have hvv := (huv v hv).trans (huv v' hv').symm
    exact ha.symm.trans ((congrArg (unaryOriginal X Y j k h) hvv).trans hb)
  apply exists_fibre_bound_of_relation rel (unaryOriginalRow X Y j m F w κ b)
    (unaryExteriorRow X Y j m F w κ b) unique
  intro u a
  rcases X.unaryOriginal_cover_of_current Y j m hh hΓ hg F w κ b u a with hz | ⟨k, h, v, rfl⟩
  · exact Or.inl hz
  · have hle := (hpr k h).2 u v F w κ b
    let weight (i : (R (k.predecessor.atAnchor 0)).Ix) :=
      Item5PositiveUnaryColumnIndex.row (j := j) (fun l => X.history l.val)
        (X.source j) (X.paired j) (T.marked X Y j m) F w κ b s u (k.column i).1
    change _ ≤ (k.color.datum.external.factorial : ENNReal)⁻¹ * (pr k h v).elim 0 weight at hle
    cases hv : pr k h v with
    | none =>
      left
      rw [hv, Option.elim, mul_zero] at hle
      exact le_antisymm hle zero_le
    | some i =>
      right
      refine ⟨k.column i, ⟨k, h, v, i, rfl, hv, rfl⟩, ?_⟩
      rw [hv] at hle
      exact hle

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
