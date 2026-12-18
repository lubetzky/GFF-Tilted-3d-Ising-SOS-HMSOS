-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureBirthEndpoints
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily Item5ChildRequest

private theorem hasOrdinaryEndpoint_of_zero
    {A : Item5AddressFamily} {F : Item5Cutoff} (h : ∀ i, A.coefficient i = 0) :
    A.HasOrdinaryEndpoint F :=
  fun i _ hz => (hz (h i)).elim

private theorem subword_eq_nil_or_singleton
    {r : ℕ} {e : CoefficientRgEdge} {word : SourceWord}
    (hw : word = [] ∨ word = [e]) (owner : Fin word.length → Fin (r + 1)) (i : Fin (r + 1)) :
    subword word owner i = [] ∨ subword word owner i = [e] := by
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · by_cases h : owner 0 = i <;> simp [subword, List.ofFn_succ, h]

private theorem Item5CenteredAddress.hasOrdinaryEndpoint_of_inheritedPairingMark
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {word : SourceWord}
    (addr : Item5CenteredAddress a word) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (hPrev : (marked (addr.childSlot l x k)).HasOrdinaryEndpoint F) :
    (addr.addressChildren (D := D) H H Γ Γ mask g g' l x old new marked).HasOrdinaryEndpoint F := by
  classical
  have h : (addressList old new marked none
      (addr.childRequests (D := D) H H Γ Γ mask l x k)).HasOrdinaryEndpoint F := by
    rw [addr.inheritedChild_requests_eq (D := D) H Γ mask l x k hk]
    apply item5_addressList_hasEndpoint_of_requests
    intro request hr
    simp only [Item5CenteredAddress.unaryInheritedRequests, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hasOrdinaryEndpoint_of_zero fun _ => rfl
    · exact hasOrdinaryEndpoint_of_zero fun i => zero_mul ((old _).coefficient i)
    · exact hPrev.scale _
  change ((Item5AddressFamily.scale _ (.product _)).withWickLinks _).HasOrdinaryEndpoint F
  refine (hasOrdinaryEndpoint_product_of_child _ F k ?_).scale _
  simpa only [hk, decide_true, Bool.true_eq_false, and_false, ite_false] using h

private theorem Item5CenteredAddress.hasOrdinaryEndpoint_of_covariance_ordinaryChild
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {word : SourceWord}
    (addr : Item5CenteredAddress a word) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k) (i : Fin (r + 1)) (hw : subword word addr.1 i = [])
    (hOrd : (new (addr.childSlot l x i)).HasOrdinaryEndpoint F)
    (hz : ∀ h : j = 0, KernelChart.z (h ▸ H : Hist 0) = 0)
    (hc : j = 0 → addr.2.2.2.1 i (Finset.mem_univ i) = .regular) :
    (addr.addressChildren (D := D) H H Γ Γ mask g g' l x old new marked).HasOrdinaryEndpoint F := by
  classical
  let site := if j ≠ 0 then some j else none
  have hSlot : (addr.childSlot l x i).word = [] := hw
  have h : (addressList old new marked site
      (addr.childRequests (D := D) H H Γ Γ mask l x i)).HasOrdinaryEndpoint F := by
    apply item5_addressList_hasEndpoint_of_requests
    intro request hr
    simp only [Item5CenteredAddress.childRequests, hk, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · by_cases hj : j = 0
      · subst j
        simp only [site, ne_eq, not_true_eq_false, ite_false, addressFamily, hSlot, hc rfl,
          item5_localChild_ordinary_zero D H (hz rfl)]
        exact hasOrdinaryEndpoint_of_zero fun _ => rfl
      · rw [show site = some j by simp [site, hj]]
        exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
    · cases site <;> exact hOrd.scale _
  change ((Item5AddressFamily.scale _ (.product _)).withWickLinks _).HasOrdinaryEndpoint F
  refine (hasOrdinaryEndpoint_product_of_child _ F i ?_).scale _
  simpa [hk, hw, site] using h

private theorem Item5PrimitivePrefix.withUnitSource_addressRemainder_zero_singleton
    {D : KernelChart} (B : Item5PrimitivePrefix D) (k : ℕ) (e : CoefficientRgEdge)
    (a b : Fin 2) (F : Item5Cutoff) (s : Item5RemainderSlot) (hs : s.word = [e])
    (hn : s.degree ≠ 2) :
    ((B.withUnitSource k e a b).addressRemainder 0 s).HasOrdinaryEndpoint F := by
  rcases s with ⟨word, n, l, x⟩
  change word = [e] at hs
  subst word
  rw [addressRemainder, ite_eq_right (List.cons_ne_nil _ _)]
  apply hasOrdinaryEndpoint_of_zero
  intro i
  change (B.withUnitSource k e a b).initial (e, []) n l x = 0
  by_cases hk : k = 0 <;>
    simp [Item5PrimitivePrefix.withUnitSource, hk, sourceLocal, liftBilinear, sourceRGRawSector,
      show n ≠ 2 from hn]

private theorem Item5CenteredAddress.hasOrdinaryEndpoint_of_unitUnaryCovariance
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) (F : Item5Cutoff) (j : ℕ)
    (d : JetKernelOneStepCanonicalSelfIndex)
    (addr : Item5CenteredAddress d.datum.family [e])
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (old marked : Item5RemainderSlot → Item5AddressFamily)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (line : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (d.datum.pairs - addr.2.1.1.val.toList.length) ×
        Fin (d.datum.pairs - addr.2.1.1.val.toList.length)))
    (hm : addr.2.2.2.2 = .inr line) :
    let U := B.withUnitSource k e a b
    let H : Hist j := fun t => U.history t.val
    (addr.addressChildren (D := D) H H (U.source j) (U.source j) d.datum.mask
      g (U.paired j).value l x old (U.addressRemainder j) marked).HasOrdinaryEndpoint F := by
  intro U H
  apply addr.hasOrdinaryEndpoint_of_unaryCovariance (List.cons_ne_nil _ _) d H H
    _ _ _ _ l x hc line hm old _ marked F
  have hWord : (addr.childSlot l x 0).word = [e] := by
    have hval : (addr.1 0).val < 1 := (addr.1 0).isLt
    have ha : addr.1 0 = 0 := Fin.ext (by change (addr.1 0).val = 0; omega)
    change subword [e] addr.1 0 = [e]
    simp [subword, List.ofFn_succ, ha]
  by_cases hj : j = 0
  · have htot := d.datum.total_degree
    simp only [Fin.sum_univ_one] at htot
    change d.1 + 2 = d.datum.pairs + d.datum.pairs + d.datum.external at htot
    have hsize : (addr.childSlot l x 0).degree = d.1 + 2 := d.datum.length 0
    have hp : 0 < d.datum.pairs := d.pairs_pos
    have he : 2 ≤ d.datum.external := d.datum.nonconstant
    have hcount : 2 < d.datum.pairs + d.datum.pairs + d.datum.external := by omega
    have hn := ne_of_gt ((hsize.trans htot).symm ▸ hcount)
    rw [hj]
    exact B.withUnitSource_addressRemainder_zero_singleton k e a b F _ hWord hn
  · exact B.withUnitSource_addressRemainder_hasOrdinaryEndpoint hz k e a b F j
      (Nat.pos_of_ne_zero hj) _ hWord

private theorem Item5FieldRootAddress.hasOrdinaryEndpoint_of_pairingMark
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) (F : Item5Cutoff)
    {j n : ℕ} {word : SourceWord} (hw : word = [] ∨ word = [e])
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Item5FieldRootAddress n word)
    (hi : i ∈ Item5FieldRootAddress.window D j (F.1.lattice j) x)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (old marked : Item5RemainderSlot → Item5AddressFamily)
    (hPrev : ∀ s, s.word = [] ∨ s.word = [e] → (marked s).HasOrdinaryEndpoint F) :
    let U := B.withUnitSource k e a b
    let H : Hist j := fun t => U.history t.val
    (i.2.addressChildren (D := D) H H (U.source j) (U.source j) i.1.datum.mask g (U.paired j).value
      (fun t => l (Fin.cast i.1.external_eq t)) (fun t => x (Fin.cast i.1.external_eq t))
      old (U.addressRemainder j) marked).HasOrdinaryEndpoint F := by
  classical
  intro U H
  rcases i with ⟨d, addr⟩
  let l' := fun t : Fin d.datum.external => l (Fin.cast d.external_eq t)
  let x' := fun t : Fin d.datum.external => x (Fin.cast d.external_eq t)
  have hParts := (Finset.mem_sigma.mp hi).2
  have hMem := ((Item5CenteredAddress.mem_window _ _ addr).mp hParts).2
  have hReg t (ht : j = 0 ∨ subword word addr.1 t ≠ []) :
      addr.2.2.2.1 t (Finset.mem_univ t) = .regular := by
    apply Finset.mem_singleton.mp
    have hnot : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ subword word addr.1 t = []) := by
      rcases ht with rfl | ht
      · simp
      · exact fun h => ht h.2.2
    simpa only [Item5CenteredState.selection, ite_eq_right hnot] using hMem t
  have hz₀ (hj : j = 0) : KernelChart.z (hj ▸ H : Hist 0) = 0 := by subst j; exact hz
  have hOrd (t : Fin (d.siblings + 1)) (ht : subword word addr.1 t = []) :
      (U.addressRemainder j (addr.childSlot l' x' t)).HasOrdinaryEndpoint F :=
    U.addressRemainder_ordinary_hasEndpoint hz j _ ht F
  cases hm : addr.2.2.2.2 with
  | inl pivot =>
    exact addr.hasOrdinaryEndpoint_of_inheritedPairingMark H _ _ _ _ _ _ old _ marked F pivot hm
      (hPrev _ (subword_eq_nil_or_singleton hw addr.1 pivot))
  | inr line =>
    rcases hw with rfl | rfl
    · exact addr.hasOrdinaryEndpoint_of_covariance_ordinaryChild H _ _ _ _ _ _ old _ marked F
        line hm 0 rfl (hOrd 0 rfl) hz₀ (fun hj => hReg 0 (Or.inl hj))
    · rcases d with ⟨d, hd⟩ | ⟨r, ⟨d, hd⟩⟩
      · have hval : (addr.1 0).val < 1 := (addr.1 0).isLt
        have ha : addr.1 0 = 0 := Fin.ext (by change (addr.1 0).val = 0; omega)
        have hWord : subword [e] addr.1 0 = [e] := by
          simp [subword, List.ofFn_succ, ha]
        have hc := hReg 0 (Or.inr (by rw [hWord]; simp))
        exact addr.hasOrdinaryEndpoint_of_unitUnaryCovariance B hz k e a b F j d g l' x'
          old marked hc line hm
      · let t : Fin (r + 2) := if addr.1 0 = 0 then ⟨1, by omega⟩ else 0
        have ht : addr.1 0 ≠ t := by
          by_cases h : addr.1 0 = 0
          · rw [show t = ⟨1, by omega⟩ from ite_eq_left h, h]
            intro ht
            have hv : (0 : ℕ) = 1 := congrArg Fin.val ht
            omega
          · exact fun ht => h (ht.trans (ite_eq_right h))
        have hw : subword [e] addr.1 t = [] := by simp [subword, List.ofFn_succ, ht]
        exact addr.hasOrdinaryEndpoint_of_covariance_ordinaryChild H _ _ _ _ _ _ old _ marked F
          line hm t hw (hOrd t hw) hz₀ (fun hj => hReg t (Or.inl hj))

private theorem Item5PrimitivePrefix.unit_addressRemainderChange_hasOrdinaryEndpoint
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hOrd : X.ordinary = Y.ordinary) (hHist : X.history = Y.history) (hz : (Y.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) (F : Item5Cutoff) :
    ∀ j s, s.word = [] ∨ s.word = [e] →
      ((X.withUnitSource k e a b).addressRemainderChange
        (Y.withUnitSource k e a b) j s).HasOrdinaryEndpoint F := by
  classical
  let U := X.withUnitSource k e a b
  let V := Y.withUnitSource k e a b
  have hH (j : ℕ) : (fun i : Fin (j + 1) => U.history i.val) = fun i => V.history i.val := by
    funext i
    exact congrFun hHist i.val
  have hSource (j : ℕ) : U.source j = V.source j := rfl
  intro j
  change ∀ s, _ → (U.addressRemainderChange V j s).HasOrdinaryEndpoint F
  induction j with
  | zero =>
    intro s _
    rw [addressRemainderChange]
    apply hasOrdinaryEndpoint_of_zero
    intro i
    have h : (⟨U.ordinary, U.initial⟩ : Item5CenteredState D) =
        ⟨V.ordinary, V.initial⟩ := by
      change Item5CenteredState.mk X.ordinary U.initial = Item5CenteredState.mk Y.ordinary U.initial
      rw [hOrd]
    change s.read ⟨V.ordinary, V.initial⟩ - s.read ⟨U.ordinary, U.initial⟩ = 0
    rw [h, sub_self]
  | succ j ih =>
    intro s hs
    rw [addressRemainderChange]
    apply HasOrdinaryEndpoint.bind
    intro i hi
    apply HasOrdinaryEndpoint.scale
    let p := (s.canonicalProbe D j i).slot
    have hp : p.word = [] ∨ p.word = [e] := by
      rcases s with ⟨word, n, l, x⟩
      change word = [] ∨ word = [e] at hs
      rcases hs with rfl | rfl
      · left
        rcases i with _ | _ <;> rfl
      · right
        exact Item5SourceTrimAddress.probe_word_of_mem D (j + 1) (e, []) n l x i _ hi
    change (U.addressFieldChange V j p (U.addressRemainder j) (V.addressRemainder j)
      (U.addressRemainderChange V j)).HasOrdinaryEndpoint F
    rw [addressFieldChange]
    apply HasOrdinaryEndpoint.bind
    intro mark _
    cases mark with
    | false =>
      rw [Item5CarryMark.addressFamily, hH j, hSource j]
      apply HasOrdinaryEndpoint.bind
      rintro (_ | (_ | _)) _
      · exact (ih p hp).scale _
      · exact hasOrdinaryEndpoint_of_zero fun i => by
          change item5ProductMark _ _ _ * (U.addressRemainder j p).coefficient i = 0
          simp only [item5ProductMark, sub_self, mul_zero, zero_mul]
      · exact hasOrdinaryEndpoint_of_zero fun _ => sub_self _
    | true =>
      rw [addressFieldMarks]
      apply HasOrdinaryEndpoint.bind
      intro π _
      apply HasOrdinaryEndpoint.scale
      apply HasOrdinaryEndpoint.bind
      intro addr ha
      let q := (p.exteriorProbe D π).slot
      have hq : q.word = p.word := by
        rcases p with ⟨word, n, l, x⟩
        cases word with
        | nil => cases n <;> rfl
        | cons => rfl
      rw [hH j, hSource j]
      exact Item5FieldRootAddress.hasOrdinaryEndpoint_of_pairingMark Y hz k e a b F
        (by rwa [hq]) q.legs q.positions addr ha (U.paired j).value
        (U.addressRemainder j) (U.addressRemainderChange V j) ih

private theorem Item5Observation.addressBilinear_hasOrdinaryEndpoint_of_pairingChange
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hOrd : X.ordinary = Y.ordinary) (hHist : X.history = Y.history) (hz : (Y.history 0).2 = 0)
    (hOut : X.outgoing = Y.outgoing) (j k : ℕ) (e : CoefficientRgEdge) (a b u v : Fin 2)
    (F : Item5Cutoff) :
    (addressBilinear (X.withUnitSource k e a b) (Y.withUnitSource k e a b) j e u v).HasOrdinaryEndpoint F := by
  classical
  let U := X.withUnitSource k e a b
  let V := Y.withUnitSource k e a b
  have hH : (fun i : Fin (j + 1) => U.history i.val) = fun i => V.history i.val := by
    funext i
    exact congrFun hHist i.val
  have hSrc : U.source j = V.source j := rfl
  have hRatio : U.outgoing j = V.outgoing j := congrFun hOut j
  change (addressBilinear U V j e u v).HasOrdinaryEndpoint F
  rw [addressBilinear]
  apply HasOrdinaryEndpoint.bind
  rintro ⟨x, π, row | row⟩ hi
  · apply HasOrdinaryEndpoint.scale
    rw [hH, hSrc]
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) (π i), JetMultiIndex.zero)
    let y : Fin 2 → Pt := fun i => x (π i) + anchor e
    have hin := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hi).2).2
    have hrow : row ∈ Item5FieldRootAddress.window D j (F.1.lattice j) y :=
      Finset.inl_mem_disjSum.mp hin
    have hPrev := X.unit_addressRemainderChange_hasOrdinaryEndpoint Y hOrd hHist hz k e a b F j
    exact Item5FieldRootAddress.hasOrdinaryEndpoint_of_pairingMark Y hz k e a b F
      (Or.inr rfl) l y row hrow (U.paired j).value (U.addressRemainder j)
      (U.addressRemainderChange V j) hPrev
  · dsimp only
    rw [hRatio, sub_self, mul_zero]
    exact hasOrdinaryEndpoint_of_zero fun _ => zero_mul _

/-- In a pure pairing comparison the actual chronological unit addresses
all retain an ordinary endpoint whenever their selected coefficient is
nonzero. This includes the endpoint switch and every earlier trim. -/
theorem Item5Observation.addressChronological_unit_hasOrdinaryEndpoint_of_pairingChange
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hOrd : X.ordinary = Y.ordinary) (hHist : X.history = Y.history) (hz : (Y.history 0).2 = 0)
    (hOut : X.outgoing = Y.outgoing) (j k : ℕ) (e : CoefficientRgEdge) (a b u v : Fin 2)
    (F : Item5Cutoff) :
    (addressChronological X Y j (.unit k e a b u v)).HasOrdinaryEndpoint F := by
  classical
  rw [addressChronological]
  apply HasOrdinaryEndpoint.bind
  rintro (_ | t) _
  · let Z := X.replaceBefore Y 0
    change (addressBilinear (X.withUnitSource k e a b) (Z.withUnitSource k e a b) j e u v).HasOrdinaryEndpoint F
    have hh : X.history = Z.history := by simp [Z, Item5PrimitivePrefix.replaceBefore]
    have ho : X.outgoing = Z.outgoing := by simp [Z, Item5PrimitivePrefix.replaceBefore]
    have hz' : (Z.history 0).2 = 0 := by rw [← hh, hHist, hz]
    exact addressBilinear_hasOrdinaryEndpoint_of_pairingChange X Z hOrd hh hz' ho j k e a b u v F
  · let Z := X.replaceBefore Y t.val
    let Z' := X.replaceBefore Y (t.val + 1)
    change (addressBilinear (Z.withUnitSource k e a b) (Z'.withUnitSource k e a b) j e u v).HasOrdinaryEndpoint F
    have hh : Z.history = Z'.history := by simp [Z, Z', Item5PrimitivePrefix.replaceBefore, hHist]
    have hz' : (Z'.history 0).2 = 0 := by simpa [Z', Item5PrimitivePrefix.replaceBefore, hHist] using hz
    have ho : Z.outgoing = Z'.outgoing := by simp [Z, Z', Item5PrimitivePrefix.replaceBefore, hOut]
    exact addressBilinear_hasOrdinaryEndpoint_of_pairingChange Z Z' rfl hh hz' ho j k e a b u v F

end TiltedIsing.Impl.RG.Packet3
