-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialBranch

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchAllocationBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
import Mathlib.Tactic

/-! # Shell-zero branching with a translation-uniform endpoint envelope -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (initialEndpointEmptySlice initialEndpointEmptySlice_tsum_le
  allocationLength_eq_zero_of_full untouchedBranchSeries_le_of_activityArrays)

section Child

variable {D : KernelChart} {r m : ℕ}

/-- The shell-zero positive child uses a uniform envelope at its own source pin. Its majorant has no running-local contribution. -/
theorem rootedRequestMass_initial_positive_of_predecessorEnvelope
    (X : Item5PrimitivePrefix D)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) {o : ℕ}
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {κ τ b : ℝ} (hb : 0 ≤ b) {C : ENNReal}
    (hC : let s := infraredScale D.shell 0
      Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
        (D.item5PositiveAddressTransport.remainder X 0 o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) C) :
    let s := infraredScale D.shell 0
    let ζ := 1 + KernelChart.z (fun k : Fin 1 => X.history k.val)
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ C ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
        (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family pivot owner t)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree i
        let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X 0 d pivot v F κ τ i keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
  intro s ζ
  obtain ⟨A, hA, hsum⟩ := hC
  let B (p : Item5RelativeSourceSlot o) := ∑' a : (X.addressRemainder 0 (p.atAnchor 0)).Ix, A ⟨p, a⟩
  refine ⟨B, ?_, ?_⟩
  · rw [show (∑' p, B p) = ∑' v, A v from (ENNReal.tsum_sigma' A).symm]
    exact hsum
  · intro d pivot π h c hc z x f v p e
    by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
    · rw [ite_eq_left hm]
      have hlocal (u : Pt) (r : Item5RelativeSourceSlot o) : let p := r.atAnchor u
          r.weight κ b s s u * ‖(Item5CenteredState.localState D).prepared
            (fun k : Fin 1 => X.history k.val) (X.source 0) p.word p.degree p.legs p.positions‖ₑ ≤ 0 := by
        intro p
        have hp : p.word ≠ [] := by
          intro he
          have hlen : p.word.length = o + 1 := List.length_ofFn
          rw [he, List.length_nil] at hlen
          exact Nat.succ_ne_zero o hlen.symm
        simp only [X.prepared_positiveLocal_zero p hp, enorm_zero, mul_zero, le_rfl]
      have hrow := rootedRequestMass_positive_env_of_labelMajorants X 0 d pivot owner i ho
        (d.length i) F τ keep κ b hb (fun _ => 0) A hlocal hA π h c hc z x
      simp only [ite_self, zero_add] at hrow
      exact hrow
    · refine ⟨fun _ => 0, fun u a => ?_, by simp [hm]⟩
      exact (mul_eq_zero.mpr (Or.inr (rootedRequestMass_positive_eq_zero_of_mask
        X 0 d pivot owner i ho π h c hc z x hm F κ τ keep u a))).le

end Child

/-- Shell-zero price of a child whose positive orders have a common
envelope factor for each allocated source. -/
@[expose] noncomputable def initialEnvelopeChildCap (G ordinary tagged : ENNReal)
    (tags : Set (Option ℕ)) (tag : Bool) (l : ℕ) (c : Item5InputComponent) : ENNReal :=
  if c = .regular then
    if l = 0 then (if tag then if none ∈ tags then tagged else 0 else ordinary)
    else if tag then 0 else G ^ l
  else 0

/-- At shell zero the untouched fixed-allocation product uses the original
regular selections, the same field pin for empty children and the paid
source pin for positive children. -/
theorem untouchedInitialAllocation_env_of_predecessorEnvelope
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D)
    (hz : (X.history 0).2 = 0)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b c₁ cΓ M δ q : ℝ} {G : ENNReal} (hG : G < ⊤)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q) →
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    (∀ o tag, o ≤ m → Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 o) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
      (if tag then 0 else G ^ (o + 1))) →
    let B tag i := initialEnvelopeChildCap G (ENNReal.ofReal δ) (ENNReal.ofReal q)
      tags tag (item5AllocationSlots owner i).length (c i)
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))
    let row tag (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X 0 (pivot r) owner c) :=
      Item5UntouchedRootedColumn.row F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s t u
        (Item5UntouchedRootedColumn.groupedEquiv X 0 m pivot ⟨r, owner, c, p⟩)
    Env (row false) (cap * ∏ i, B false i) ∧
    Env (row true) (cap * ∑ p, ∏ i, B (i == p) i) := by
  intro s t hOrd hTag keep hEnd B cap row
  let H : Hist 0 := fun k => X.history k.val
  let ζ := 1 + KernelChart.z H
  have hζ : ζ = 1 := by change 1 + (X.history 0).2 = 1; rw [hz, add_zero]
  have hchildren (tag : Bool) (i : Fin (r + 2)) :
      ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
        (∑' n, ∑ l, A n l) ≤ B tag i ∧
        ∀ (d : JetKernelOneStepColorDatum (r + 2)),
          let a := d.family
          let Z j := Item5ChildAllocation (L := JetLeg) a (pivot r d) owner j
          let n := (a.words i).length
          let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
          ∃ U : Z i → ENNReal,
            (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
            (c i ≠ .regular → ∀ z, U z = 0) ∧
            ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
              (z : ∀ j, Z j) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
              let α j := (jetKernelOneStepRelativeOccurrence a (pivot r d) (fun j => (z j).1) j).1
              let v : Item5UntouchedRootedLabel a m (pivot r d) := ⟨π, owner, h, c, z, x⟩
              let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
              (∀ j, c j ∈ Item5CenteredState.selection D 0 ((item5AllocationSlots owner j).map (z j).2)) →
                Env (fun u p => e * rootedRequestMass X 0 d (pivot r d) v F κ τ i (keep tag) u p) (U (z i)) := by
    by_cases hc : c i = .regular
    · cases hl : (item5AllocationSlots owner i).length with
      | zero =>
        have hi := List.length_eq_zero_iff.mp hl
        have hik : i ≠ owner 0 := by
          intro he
          have hm := item5AllocationSlots_mem owner i ⟨0, he.symm⟩
          rw [hi] at hm
          exact List.not_mem_nil hm
        refine ⟨initialEndpointEmptySlice X X (owner 0) i F κ τ b (keep tag), ?_, ?_⟩
        · refine (initialEndpointEmptySlice_tsum_le X X (owner 0) i F hb.le
            (keep tag) hτ hwide).trans ?_
          simp only [hik, ite_false, ite_self]
          unfold B initialEnvelopeChildCap
          rw [hc, ite_eq_left rfl, hl, ite_eq_left rfl]
          cases tag
          · simpa only [keep, ite_true, Bool.false_eq_true, ite_false] using hOrd
          · by_cases hnone : none ∈ tags
            · simpa [keep, hnone] using hTag hnone
            · simp [keep, hnone]
        · intro d a Z n g
          have he : g = sineBranchDegreeWeight b s n := by
            unfold g sineBranchDegreeWeight engineeringDimension
            ring_nf
          rw [he]
          obtain ⟨U, hU, hr⟩ := rootedRequestMass_initial_empty_env_of_regular
            X hz d (pivot r d) owner (owner 0) i hik hi c hc F κ b τ hb.le (keep tag)
          exact ⟨U, hU, fun hn => (hn hc).elim, fun π h z x _ => hr π h z x⟩
      | succ o =>
        obtain ⟨P, hP, hp⟩ := rootedRequestMass_initial_positive_of_predecessorEnvelope
          X owner i hl F (keep tag) hb.le (hEnd o tag (by
            have hlbound : (item5AllocationSlots owner i).length ≤ m + 1 := by
              unfold item5AllocationSlots
              exact (List.length_filterMap_le _ _).trans (by simp)
            omega))
        obtain ⟨hpartition, hU⟩ := rootedRequestMass_positive_env_and_colorSum_of_majorant
          X 0 owner i hl F κ τ b (keep tag) P hp
        refine ⟨fun n α => ∑' p : Item5SourcePlacement (n + 2) o 0, P ⟨n, p, α⟩,
          hpartition.trans_le (hP.trans ?_), ?_⟩
        · cases tag <;> simp only [B, initialEnvelopeChildCap, hc, hl, Nat.add_one_ne_zero,
            ite_true, ite_false, Bool.false_eq_true, le_rfl]
        · intro d a Z n g
          obtain ⟨U, hsum, hrow⟩ := hU d (pivot r d) c (M * s)
          refine ⟨U, ?_, fun hn => (hn hc).elim, ?_⟩
          · change (∑' z, U z) ≤ _
            have ht : (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * _ := hsum
            simpa only [hζ, inv_one, one_pow, enorm_one, one_mul] using ht
          · intro π h z x α v e hsel
            have ht := (hrow π h z x).1 hsel
            rw [hl] at ht
            exact ht
    · refine ⟨fun _ _ => 0, by simp [B, initialEnvelopeChildCap, hc], ?_⟩
      intro d a Z n g
      refine ⟨fun _ => 0, by simp, fun _ _ => rfl, ?_⟩
      intro π h z x α v e hsel
      exact (hc (by simpa [Item5CenteredState.selection] using hsel i)).elim
  choose A hA hrows using hchildren
  have hfinite tag i : (∑' n, ∑ l, A tag i n l) < ⊤ := by
    refine (hA tag i).trans_lt ?_
    unfold B initialEnvelopeChildCap
    split_ifs <;> first | exact ENNReal.zero_lt_top | exact ENNReal.ofReal_lt_top |
      exact ENNReal.pow_lt_top hG
  have hbound := untouchedFixedAllocation_env_of_childLabelSlices X 0 word hw pivot owner c F tags
    hκ hτ hb hc₁ hcΓ hM hg A hfinite (by rw [show 1 + KernelChart.z H = 1 from hζ]; exact one_ne_zero)
    (by
      change 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1
      simpa only [hζ, norm_one, mul_one, div_one] using hreserve)
    (by
      intro d tag i a Z n g
      obtain ⟨U, hU, hzero, hrow⟩ := hrows tag i d
      refine ⟨U, U, ?_, ?_⟩
      · change (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * _
        rw [hζ, inv_one, one_pow, enorm_one, one_mul]
        exact hU
      · intro π h z x α v e L
        refine ⟨hrow π h z x, ?_⟩
        by_cases hc : c i = .regular
        · have hreg : L = none := by
            simp only [L, hc, Item5CenteredState.component, item5CenteredChild]
          rw [hreg, Option.elim_none, ENNReal.ofReal_one, one_mul]
        · rw [hzero hc, mul_zero])
  refine ⟨hbound.1.of_le (fun u p =>
      (fixedAllocationRow_eq_grouped pivot owner c F _ κ b u p).symm.le) ?_,
    hbound.2.of_le (fun u p =>
      (fixedAllocationRow_eq_grouped pivot owner c F _ κ b u p).symm.le) ?_⟩
  · exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hA false i) cap
  · exact mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hA (i == p) i) cap

/-- The initial branch prices the tagged ordinary endpoint even at zero
activity. The envelope factor is paid once for each allocated source. -/
theorem untouchedWickBranch_initial_env_of_predecessorEnvelope {D : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix D) (hz : (X.history 0).2 = 0)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b c₁ cΓ M δ q : ℝ} {G : ENNReal} (hG : G < ⊤)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let lam := c₁ / cΓ
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q) →
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    (∀ o tag, o ≤ m → Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 o) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
      (if tag then 0 else G ^ (o + 1))) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s t)
      ((if tag then ENNReal.ofReal q else 1) * G ^ (m + 1) *
        ((if tag then ENNReal.ofReal (2 * lam) else ENNReal.ofReal (2 * lam * δ)) + S)) := by
  intro s t lam S hOrd hTag keep hEnd tag
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
    (item5AllocationSlots owner i).length
  let A r owner z i := initialEnvelopeChildCap G (ENNReal.ofReal δ) (ENNReal.ofReal q)
    tags z (l r owner i)
  let B r owner z i := ∑ c ∈ Item5InputComponent.all, A r owner z i c
  have hchild r owner z i :
      B r owner z i ≤ if l r owner i = 0 then (if z then ENNReal.ofReal q else ENNReal.ofReal δ)
        else if z then 0 else G ^ l r owner i := by
    have hsum : B r owner z i = A r owner z i .regular := by
      unfold B
      rw [Finset.sum_eq_single_of_mem .regular (by simp [Item5InputComponent.all])]
      intro c _ hc
      simp only [A, initialEnvelopeChildCap, hc, ite_false]
    rw [hsum]
    by_cases hl : l r owner i = 0
    · cases z <;> by_cases ht : none ∈ tags <;> simp [A, initialEnvelopeChildCap, hl, ht]
    · cases z <;> simp [A, initialEnvelopeChildCap, hl]
  have hfull r owner i (h : l r owner (owner 0) = m + 1) :
      B r owner false i ≤ (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal 1 else ENNReal.ofReal δ) ∧
      B r owner true i ≤ ENNReal.ofReal q * (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal 0 else 1) := by
    by_cases hi : i = owner 0
    · subst i
      exact ⟨by simpa [h] using hchild r owner false (owner 0),
        by simpa [h] using hchild r owner true (owner 0)⟩
    · have he : l r owner i = 0 := allocationLength_eq_zero_of_full owner h hi
      exact ⟨by simpa [he, hi] using hchild r owner false i,
        by simpa [he, hi] using hchild r owner true i⟩
  have hlower r owner p i (_ : l r owner (owner 0) < m + 1) :
      B r owner (if tag then i == p else false) i ≤
        (if tag = true ∧ i = p then ENNReal.ofReal q else 1) * G ^ l r owner i *
        (if i ≠ owner 0 ∧ i ≠ p ∧ l r owner i = 0 then ENNReal.ofReal δ else 1) := by
    refine (hchild r owner (if tag then i == p else false) i).trans ?_
    by_cases hzero : l r owner i = 0
    · by_cases hi : i = owner 0
      · subst i
        have hm := item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩
        rw [List.length_eq_zero_iff.mp hzero] at hm
        exact (List.not_mem_nil hm).elim
      · by_cases hp : i = p
        · subst p
          cases tag <;> simp [hzero, hi, ENNReal.ofReal_le_one.mpr hδ₁]
        · cases tag <;> simp [hzero, hi, hp, beq_iff_eq]
    · by_cases hp : i = p
      · subst p
        cases tag <;> simp [hzero]
      · cases tag <;> simp [hzero, hp, beq_iff_eq]
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  refine (Item5UntouchedRootedColumn.original_env_of_fixedAllocation_products X 0 m pivot word hw
    lam tag F w κ b s t A ?_).of_le (fun _ _ => le_rfl) ?_
  · intro r owner c
    have h := untouchedInitialAllocation_env_of_predecessorEnvelope X hz word hw pivot owner c F tags
      hG hκ hτ hb hwide hc₁ hcΓ hM hreserve hg hOrd hTag hEnd
    cases tag
    · exact h.1
    · exact h.2
  · have h := untouchedBranchSeries_le_of_activityArrays word hw lam δ 1 0 tag
      (div_nonneg hc₁ hcΓ.le) hδ hδ₁ zero_le_one le_rfl hsmall 1 G (ENNReal.ofReal q) le_rfl
      B hfull hlower
    simpa only [mul_one, mul_zero, zero_add, one_pow, one_mul] using h

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
