-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialPositive
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import Mathlib.Tactic

/-! # Relative-profile initial covariance births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem initialPositiveCovarianceColorSlices_of_relativeEnvelope
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D)
    (hz : (Y.history 0).2 = 0)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b : ℝ} (hb : 0 ≤ b) {cap : ENNReal}
    (hcap : let s := infraredScale D.shell 0
      Env (item5RelativeOccurrenceRow (Y.addressRemainder 0)
        (D.item5PositiveAddressTransport.remainder Y 0 o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap) :
    let s := infraredScale D.shell 0
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, B n l) ≤ cap ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular),
        let a := d.family
        let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
            (mark : Fin h.1.val.toList.length ⊕
              (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
            let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            Env (fun u p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro s
  let P := Y.addressRemainder 0
  let H : Hist 0 := fun k => Y.history k.val
  have hH : KernelChart.z H = 0 := hz
  obtain ⟨R, hR, hRsum⟩ :=
    hcap
  let M (p : Item5RelativeSourceSlot o) := ∑' k : (P (p.atAnchor 0)).Ix, R ⟨p, k⟩
  have hM : (∑' p, M p) ≤ cap :=
    (ENNReal.tsum_sigma' R).symm.trans_le hRsum
  refine ⟨fun n l => ∑' p : Item5SourcePlacement (n + 2) o 0, M ⟨n, p, l⟩,
    (item5RelativeSourceSlot_tsum_colorSlices_eq M).trans_le hM, ?_⟩
  intro d pivot c hc a Z n g
  let p := item5BranchChildSourceSlot a pivot owner i ho (d.length i)
  let U (z : Z i) := if d.mask i (Prod.fst ∘ z.1.val) then M (p z) else 0
  refine ⟨U, (item5BranchChildSourceSlot_tsum_color_eq d pivot owner i ho M).le, ?_⟩
  · intro π h z x mark α v e
    have hl := relativeOccurrence_childLegs a pivot owner z i
    have hm : (α ∘ (a.words i).get) ∘ Fin.cast (d.length i).symm = (p (z i)).2.2 :=
      congrArg (fun f => f ∘ Fin.cast (d.length i).symm) hl
    have hjet {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg) :
        jetWordOrder f = jetWordOrder (f ∘ Fin.cast h.symm) := by
      subst n'
      rfl
    have hj : jetWordOrder (α ∘ (a.words i).get) = jetWordOrder (p (z i)).2.2 :=
      (hjet (d.length i) _).trans (congrArg (fun f : Fin (d.degree i + 2) → JetLeg => jetWordOrder f) hm)
    have he : e = ENNReal.ofReal (b ^ (d.degree i + 2) / (d.degree i + 2).factorial *
        s ^ (-engineeringDimension (d.degree i + 2) (o + 1)) * s ^ jetWordOrder (p (z i)).2.2) := by
      unfold e g
      rw [ho, hj, show n = d.degree i + 2 from d.length i]
    rw [he]
    by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
    · have hlocal (u : Pt) (r : Item5RelativeSourceSlot o) :
          let q := r.atAnchor u
          r.weight κ b s s u * ‖(Item5CenteredState.localState D).prepared H (Y.source 0)
            q.word q.degree q.legs q.positions‖ₑ ≤ 0 := by
        intro q
        have hn : q.word ≠ [] := by
          have hlen : q.word.length = o + 1 := List.length_ofFn
          intro hz
          rw [hz, List.length_nil] at hlen
          omega
        have heq : (Item5CenteredState.localState D).prepared H (Y.source 0)
            q.word q.degree q.legs q.positions = 0 := by
          cases hw : q.word with
          | nil => exact (hn hw).elim
          | cons f fs =>
            simp only [Item5CenteredState.prepared, Item5CenteredState.localState, hw,
              KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd, mul_zero,
              ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
        rw [heq, enorm_zero, mul_zero]
      have hh := rootedRequestMass_positiveCovariance_env_of_labelMajorants X Y 0 d pivot owner i
        ho (d.length i) F τ keep κ b hb (fun _ => 0) R hlocal hR π h mark c hc z x
      refine hh.of_le (fun _ _ => le_rfl) ?_
      change (if keep [] then 0 else 0) + ‖(1 + KernelChart.z H)⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
        M (p (z i)) ≤ U (z i)
      simp only [hH, add_zero, inv_one, one_pow, enorm_one, one_mul, ite_self, U, hm, ite_true, zero_add, le_refl]
    · refine ⟨fun _ => 0, fun u p₀ => ?_, by simp⟩
      change _ * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p₀ ≤ 0
      rw [rootedRequestMass_eq_zero_of_covarianceMask X Y 0 d pivot v i mark rfl hm F κ τ keep,
        mul_zero]

private theorem covarianceColor_zero_env_of_relativeEnvelopes
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D)
    (word : SourceWord) (hw : word.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b c₁ cΓ M activity G : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hb : 0 < b) (hwide : κ + 12 * τ ≤ κWide)
    (htX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M activity)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hact : 0 ≤ activity)
    (hzX : (X.history 0).2 = 0) (hzY : (Y.history 0).2 = 0)
:
    let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
    let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
    let s := infraredScale D.shell 0
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    (∀ o tag, Env (item5RelativeOccurrenceRow (new.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder new 0 o) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
        (if tag then 0 else ENNReal.ofReal (G ^ (o + 1)))) →
    let len (i : Fin (r + 2)) := (item5AllocationSlots owner i).length
    let budget tag i := if len i = 0 then
      (if keep tag [none] then wickJoinedNormAt Y.ordinary κWide b s else 0)
      else if tag then 0 else ENNReal.ofReal (G ^ len i)
    ∃ B : Bool → Fin (r + 2) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∀ tag i, (∑' n, ∑ l, B tag i n l) ≤ budget tag i) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length),
        let mass tag i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          B tag i (d.degree i) l else 0
        let alloc := ((2 : ℝ) ^ word.length)⁻¹ *
          ((word.length.factorial : ℝ)⁻¹ *
            ∏ i, ((subword word (owner ∘ Fin.cast hw) i).length.factorial : ℝ))
        let coeff := if r + 1 ≤ d.pairs then
          ENNReal.ofReal activity * (ENNReal.ofReal alloc *
            ENNReal.ofReal (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d
              (1 / Real.sqrt (2 * (95 / 96 : ℝ)))
              (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) else 0
        let row (tag : Bool) := CovarianceColorColumn.row (X := old) (Y := new) (j := 0) (d := d)
          (pivot := pivot) (owner := owner) (c := c) F κ τ b (keep tag)
        Env (row false) (coeff * ∏ i, mass false i) ∧
        Env (row true) (coeff * ∑ p, ∏ i, mass (i == p) i) := by
  intro old new s keep hPred len budget
  have hz : (new.history 0).2 = 0 := hzY
  have hlabels (tag : Bool) (i : Fin (r + 2)) :
      ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
        (∑' n, ∑ l, B n l) ≤ budget tag i ∧
        ∀ (d : JetKernelOneStepColorDatum (r + 2))
          (pivot : ∀ k, Fin (d.family.words k).length),
          let a := d.family
          let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
          let n := (a.words i).length
          let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (len i))
          ∃ U : Z i → ENNReal,
            (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
              B (d.degree i) l else 0) ∧
            ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
              (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
              (mark : Fin h.1.val.toList.length ⊕
                (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
              let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
              let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
              let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
              (∀ k, c k ∈ Item5CenteredState.selection D 0 ((item5AllocationSlots owner k).map (z k).2)) →
                Env (fun u p => e * rootedRequestMass old new 0 d pivot v F κ τ i (keep tag) u p) (U (z i)) := by
    by_cases hc : c i = .regular
    · cases hi : len i with
      | zero =>
        have hempty : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hi
        refine ⟨initialCovarianceEmptySlice new F κ b τ (keep tag), ?_, ?_⟩
        · rw [show budget tag i = _ from ite_eq_left hi]
          have hsum := initialCovarianceEmptySlice_tsum_le new F hb.le (keep tag) hτ hwide
          have hn : new.ordinary = Y.ordinary := rfl
          rw [hn] at hsum
          by_cases hk : keep tag [none] <;> simpa only [hk, ite_true, ite_false] using hsum
        · intro d pivot a Z n g
          obtain ⟨U, hU, hpoint⟩ := rootedRequestMass_zero_emptyCovariance_env_and_colorSum
            old new hz d pivot owner i hempty c hc F κ b τ hb.le (keep tag)
          refine ⟨U, hU, ?_⟩
          intro π h z x mark α v e _
          have hg : g = sineBranchDegreeWeight b s n := by
            unfold g sineBranchDegreeWeight engineeringDimension
            ring_nf
          have he := congrArg (fun g : ℝ => ENNReal.ofReal
            (g * s ^ jetWordOrder (α ∘ (a.words i).get))) hg
          change e = _ at he
          rw [he]
          exact hpoint π h z x mark
      | succ o =>
        obtain ⟨B, hB, hpoint⟩ := initialPositiveCovarianceColorSlices_of_relativeEnvelope old new hz
          owner i hi F τ (keep tag) hb.le (hPred o tag)
        refine ⟨B, ?_, ?_⟩
        · simpa only [budget, hi, Nat.succ_ne_zero, ite_false] using hB
        · intro d pivot a Z n g
          obtain ⟨U, hU, hu⟩ := hpoint d pivot c hc
          refine ⟨U, hU, ?_⟩
          intro π h z x mark α v e _
          have hu' := hu π h z x mark
          dsimp only at hu'
          rw [show (item5AllocationSlots owner i).length = o + 1 from hi] at hu'
          exact hu'
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro π h z x mark α v e hall
      have hi : c i = .regular := by simpa [Item5CenteredState.selection] using hall i
      exact (hc hi).elim
  choose B hB hchildren using hlabels
  refine ⟨B, hB, ?_⟩
  intro d pivot mass alloc coeff row
  have hζX : 1 + (X.history 0).2 ≠ 0 := by simp [hzX]
  have hζY : 1 + (Y.history 0).2 ≠ 0 := by simp [hzY]
  have hUX : ‖1 + (X.history 0).2‖ ≤ (97 / 96 : ℝ) := by norm_num [hzX]
  have hUY : ‖1 + (Y.history 0).2‖ ≤ (97 / 96 : ℝ) := by norm_num [hzY]
  have hprice : ‖1 + (Y.history 0).2‖ * activity + ‖(Y.history 0).2 - (X.history 0).2‖ ≤ activity := by
    simp [hzX, hzY]
  have hlo : (95 / 96 : ℝ) ≤ ‖1 + (Y.history 0).2‖ := by norm_num [hzY]
  refine covarianceColor_env_of_labelSlices X Y 0 d pivot word hw owner c F tags
    hκ hτ hb htX htY htXY hζX hζY hact h₁ hΓ hM (by norm_num) hUX hUY hprice
    (by norm_num) hlo B ?_
  intro tag i
  by_cases hc : c i = .regular
  · obtain ⟨U, hU, hpoint⟩ := hchildren tag i d pivot
    refine ⟨U, U, ?_, ?_⟩
    · simpa only [hzY, add_zero, inv_one, one_pow, enorm_one, one_mul] using hU
    · intro π h z x mark α v e L
      refine ⟨hpoint π h z x mark, ?_⟩
      have hL : L = none := by
        unfold L
        simp only [hc, Item5CenteredState.component, item5CenteredChild]
      simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_refl]
  · refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
    intro π h z x mark α v e L
    refine ⟨fun hall => (hc ?_).elim, by simp⟩
    simpa [Item5CenteredState.selection] using hall i

/-- At shell zero the full covariance birth on the original cutoff
retains one envelope factor per allocated source. The endpoint
positions enter through the uniform relative envelope. -/
theorem sourceWickCovariance_zero_env_of_relativeEnvelopes
    {b c₁ cΓ M : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ δ q activity g : ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
      (hδ : 0 ≤ δ) (hq : 0 ≤ q) (ha : 0 ≤ activity) (hg : 0 ≤ g)
      (hδ₁ : (Item5InputComponent.all.card : ℝ) * δ ≤ 1)
      (hsmall : c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1)
      (htX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M activity)
      (hzX : (X.history 0).2 = 0) (hzY : (Y.history 0).2 = 0)
      (hOrd : wickJoinedNormAt Y.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
      (hTagged : none ∈ tags →
        wickJoinedNormAt Y.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal q),
      let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
      let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
      let s := infraredScale D.shell 0
      let A := old.sourceWickAddresses new 0 false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new 0 false (v.1.atAnchor 0) v.2 ≠ .child
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      (∀ o tag, Env (item5RelativeOccurrenceRow (new.addressRemainder 0)
        (D.item5PositiveAddressTransport.remainder new 0 o) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
        (if tag then 0 else ENNReal.ofReal (g ^ (o + 1)))) →
      ∀ tag, Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick old new 0 false m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u v else 0)
        (ENNReal.ofReal (C * (if tag then q else 1) * activity * g ^ (m + 1))) := by
  obtain ⟨C₀, hC₀, hcount⟩ := sourceWickCovariance_env_of_countedColorSlices
    (zero_lt_one.trans_le hb) hΓ hdegree
  let k : ℝ := Item5InputComponent.all.card
  let S := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
  have hS : S < ⊤ := item5_covarianceBirth_allocationConstant_lt_top (m + 1)
  let L := C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1) * S.toReal
  let C := max 1 k ^ (m + 2) * L + 1
  have hk : 0 ≤ k := by unfold k; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro D X Y F tags κ κWide τ δ q activity g hκ hτ hwide hδ hq ha hg hδ₁ hsmall htX htY htXY
    hzX hzY hOrd hTagged old new s A covariance keep hPred tag
  let G := max 1 k * g
  have hG : 0 ≤ G := by unfold G; positivity
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let l {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) i := (item5AllocationSlots owner i).length
  let budget {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) (a : Bool) i :=
    if l owner i = 0 then (if keep a [none] then wickJoinedNormAt Y.ordinary κWide b s else 0)
    else if a then 0 else ENNReal.ofReal (g ^ l owner i)
  have hlabels (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) :=
    covarianceColor_zero_env_of_relativeEnvelopes X Y word hw owner c F tags hκ hτ
      (zero_lt_one.trans_le hb) hwide htX htY htXY h₁ hΓ hM ha hzX hzY hPred
  choose B hB hrows using hlabels
  let B' (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (p : Fin (r + 2))
      (c : Fin (r + 2) → Item5InputComponent) (i : Fin (r + 2)) := B r owner c (tag && (i == p)) i
  let Q : ℝ := if tag then k * q else 1
  have hQ : 0 ≤ Q := by unfold Q; split <;> positivity
  have hkc : ENNReal.ofReal k = (Item5InputComponent.all.card : ENNReal) := ENNReal.ofReal_natCast _
  have hEstimate := hcount old new 0 m word hw pivot F κ τ c₁ (k * δ)
    (ENNReal.ofReal G) (ENNReal.ofReal Q) (ENNReal.ofReal activity)
    (keep tag) h₁ (mul_nonneg hk hδ) hδ₁ hsmall ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top B'
  refine (hEstimate ?_ ?_).of_le (fun _ _ => le_rfl) ?_
  · intro r owner p c i
    have hsum : (∑' n, ∑ x, B' r owner p c i n x) ≤ budget owner (tag && (i == p)) i :=
      hB r owner c (tag && (i == p)) i
    have hword : (subword word (owner ∘ Fin.cast hw) i).length = l owner i := by
      rw [item5_subword_eq_allocationSlots, List.length_map]
      let E : {t : Fin word.length // (owner ∘ Fin.cast hw) t = i} ≃
          {t : Fin (m + 1) // owner t = i} :=
        (finCongr hw).subtypeEquivOfSubtype (p := fun t => owner t = i)
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (((item5AllocationSlotsEquiv (owner ∘ Fin.cast hw) i).trans E).trans
          (item5AllocationSlotsEquiv owner i).symm)
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← hkc, hword]
    by_cases he : l owner i = 0
    · simp only [budget, he, ite_true, pow_zero, mul_one]
      by_cases ht : keep (tag && (i == p)) [none]
      · rw [ite_eq_left ht]
        by_cases hp : i = p
        · subst i
          simp only [beq_self_eq_true, Bool.and_true, ite_true]
          cases tag with
          | false =>
            refine (mul_le_mul_right hOrd _).trans ?_
            rw [← ENNReal.ofReal_mul hk]
            exact ENNReal.ofReal_le_ofReal hδ₁
          | true =>
            rw [show ENNReal.ofReal Q = ENNReal.ofReal (k * q) from rfl,
              ENNReal.ofReal_mul hk]
            have ht' : none ∈ tags := by simpa [keep] using ht
            exact mul_le_mul_right (hTagged ht') _
        · rw [ite_eq_right hp, ENNReal.ofReal_mul hk]
          exact mul_le_mul_right hOrd _
      · rw [ite_eq_right ht, mul_zero]
        exact zero_le
    · simp only [budget, he, ite_false]
      by_cases ht : (tag && (i == p)) = true
      · rw [ite_eq_left ht, mul_zero]
        exact zero_le
      · rw [ite_eq_right ht]
        have hprovider : (if i = p then ENNReal.ofReal Q else 1) = 1 := by
          by_cases hp : i = p
          · subst i
            have htag : tag = false := by simpa using ht
            simp [htag, Q]
          · exact ite_eq_right hp
        rw [hprovider, one_mul, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_pow hG]
        apply ENNReal.ofReal_le_ofReal
        unfold G
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ((le_max_right 1 k).trans (le_self_pow₀ (le_max_left ..) he))
          (pow_nonneg hg _)
  · intro r owner c d
    obtain ⟨h₀, h₁'⟩ := hrows r owner c d (pivot r d)
    cases tag
    · refine h₀.of_le (fun _ _ => le_rfl) ?_
      refine (le_sum_const_at (0 : Fin (r + 2)) _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro p _
      simp only [B', Bool.false_and]
      by_cases hp : r + 1 ≤ d.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      ac_rfl
    · refine h₁'.of_le (fun _ _ => le_rfl) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simp only [B', Bool.true_and]
      by_cases hp : r + 1 ≤ d.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      all_goals exact le_of_eq (by ac_rfl)
  · rw [hw]
    change ENNReal.ofReal Q * ENNReal.ofReal activity * (ENNReal.ofReal G ^ (m + 1) *
      (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1)) * S)) ≤ _
    rw [← ENNReal.ofReal_toReal hS.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * _),
      ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul (pow_nonneg hG _),
      ← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_mul (mul_nonneg hQ ha)]
    apply ENNReal.ofReal_le_ofReal
    change Q * activity * (G ^ (m + 1) * L) ≤ _
    have hq' : Q ≤ max 1 k * (if tag then q else 1) := by
      cases tag
      · simpa [Q] using le_max_left 1 k
      · exact mul_le_mul_of_nonneg_right (le_max_right 1 k) hq
    calc
      _ ≤ max 1 k * (if tag then q else 1) * activity * (G ^ (m + 1) * L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' ha) (by positivity)
      _ = (C - 1) * (if tag then q else 1) * activity * g ^ (m + 1) := by
        unfold C G
        rw [mul_pow, pow_succ' _ (m + 1)]
        ring
      _ ≤ C * (if tag then q else 1) * activity * g ^ (m + 1) := by gcongr <;> first | positivity | linarith

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
