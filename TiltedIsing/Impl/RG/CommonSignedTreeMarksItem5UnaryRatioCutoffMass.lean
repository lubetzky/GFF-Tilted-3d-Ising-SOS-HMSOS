-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffMap
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthSelectedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest
import Mathlib.Tactic

/-! # The ratio columns of the original unary birth cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest Item5RemainderSlot

private theorem translateRatioRequest
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    {as bs : List Item5ChildRequest} (ht : List.Forall₂ (Translated t) as bs)
    {s : Item5RemainderSlot} {L R M L' R' M' : ℂ}
    (ha : as = unarySelectedRequests s L R M)
    (hb : bs = unarySelectedRequests (s.translateSources t) L' R' M')
    (i : (old s).Ix) :
    let I (rs : List Item5ChildRequest) := (addressList old new marked none rs).Ix
    translateAddressList ho hn hm none none ht
      ((Equiv.cast (congrArg I ha)).symm ⟨1, i⟩) =
        (Equiv.cast (congrArg I hb)).symm ⟨1, ho s i⟩ := by
  intro I
  subst as
  subst bs
  change translateAddressList ho hn hm none none ht ⟨1, i⟩ = ⟨1, ho s i⟩
  unfold translateAddressList
  have hnext : ∀ (p : (3 : ℕ) = 3)
      (h : Translated t (.oldRemainder s R)
        ((unarySelectedRequests (s.translateSources t) L' R' M').get (finCongr p 1))),
      (⟨finCongr p 1, translateAddress ho hn hm none none h i⟩ :
        I (unarySelectedRequests (s.translateSources t) L' R' M')) = ⟨1, ho s i⟩ := by
    intro p h
    rfl
  exact hnext ht.length_eq (ht.get (1 : Fin 3).isLt ((finCongr ht.length_eq 1).isLt))

variable {D : KernelChart} {j q n : ℕ}
  {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}

private theorem unarySelectedChildEquiv_heq
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) {s : Item5RemainderSlot} {L R M : ℂ}
    (h : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unarySelectedRequests s L R M)
    (v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix) :
    HEq (addr.unarySelectedChildEquiv H K Γ Γ' mask g g' l x old new marked hk h v) (v 0) := by
  unfold unarySelectedChildEquiv
  exact cast_heq _ _

/-- The original translation sends the second request to the same request
of the translated unary child and restores its old predecessor at that query. -/
theorem unarySelectedChildEquiv_translate_ratio
    (addr : Item5CenteredAddress a e) (t : Pt) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (hk : addr.2.2.2.2 = .inl 0)
    {s : Item5RemainderSlot} {L R M L' R' M' : ℂ}
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unarySelectedRequests s L R M)
    (hb : ((translateWord t) addr).childRequests (D := D) H K Γ Γ' mask l (fun k => x k + t) 0 =
      unarySelectedRequests (s.translateSources t) L' R' M')
    (i : (old s).Ix) :
    let addr' := (translateWord t) addr
    let x' := fun k => x k + t
    let E := addr.unarySelectedChildEquiv H K Γ Γ' mask g g' l x old new marked hk ha
    let E' := addr'.unarySelectedChildEquiv H K Γ Γ' mask g g' l x' old new marked hk hb
    let T := addr.translateChildAddresses (D := D) t H K Γ Γ' mask g g' l x ho hn hm
    E' (T (E.symm ⟨1, i⟩)) = ⟨1, ho s i⟩ := by
  intro addr' x' E E' T
  let as := addr.childRequests (D := D) H K Γ Γ' mask l x 0
  let bs := addr'.childRequests (D := D) H K Γ Γ' mask l x' 0
  let ht : List.Forall₂ (Translated t) as bs :=
    addr.childRequests_translateWord (D := D) t H K Γ Γ' mask l x 0
  let v := E.symm ⟨1, i⟩
  let I (rs : List Item5ChildRequest) := (addressList old new marked none rs).Ix
  let a₀ : I as := (Equiv.cast (congrArg I ha)).symm ⟨1, i⟩
  let a₁ : I bs := (Equiv.cast (congrArg I hb)).symm ⟨1, ho s i⟩
  have h₀ : HEq (v 0) a₀ := by
    have h := addr.unarySelectedChildEquiv_heq H K Γ Γ' mask g g' l x old new marked hk ha v
    change HEq (E v) (v 0) at h
    have he := E.apply_symm_apply ⟨1, i⟩
    exact (h.symm.trans (heq_of_eq he)).trans (cast_heq (congrArg I ha).symm _).symm
  have hT : HEq ((T v) 0) a₁ := by
    have move {o p : Option ℕ} (hO : o = none) (hP : p = none)
        (i₀ : (addressList old new marked o as).Ix) (hi : HEq i₀ a₀) :
        HEq (translateAddressList ho hn hm o p ht i₀) a₁ := by
      subst o
      subst p
      rw [eq_of_heq hi]
      exact heq_of_eq (translateRatioRequest ho hn hm ht ha hb i)
    unfold T translateChildAddresses
    dsimp only
    refine move ?_ ?_ (v 0) h₀
    · simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false]
    · have hk' : ((translateWord t) addr).2.2.2.2 = .inl 0 := hk
      simp only [hk', decide_true, Bool.true_eq_false, and_false, ite_false]
  have hf := addr'.unarySelectedChildEquiv_heq H K Γ Γ' mask g g' l x' old new marked hk hb (T v)
  exact eq_of_heq (hf.trans (hT.trans (cast_heq (congrArg I hb).symm _)))

private theorem unaryBirthRequestMass_cases
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (R M : ℂ) (hz : ∀ i, (marked s).coefficient i = 0)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (addressList old new marked none (unarySelectedRequests s 0 R M)).Ix) :
    trimOccurrenceMass (addressList old new marked none (unarySelectedRequests s 0 R M))
      F w W v = 0 ∨
      ∃ i : (old s).Ix, v = ⟨1, i⟩ ∧
        trimOccurrenceMass (addressList old new marked none (unarySelectedRequests s 0 R M))
          F w W v = ‖R‖ₑ * trimOccurrenceMass (old s) F w W i := by
  let B (k : Fin 3) := addressFamily old new marked none ((unarySelectedRequests s 0 R M).get k)
  rcases v with ⟨k, v⟩
  have he := bindUniv_occurrenceMass B F w W ⟨k, v⟩
  fin_cases k
  · left
    refine he.trans ?_
    change trimOccurrenceMass (Item5AddressFamily.single 0) F w W v = 0
    simp [trimOccurrenceMass, Item5AddressFamily.single]
  · right
    exact ⟨v, rfl, he.trans (scale_occurrenceMass (old s) R F w W v)⟩
  · left
    refine he.trans ((scale_occurrenceMass (marked s) M F w W v).trans ?_)
    simp only [trimOccurrenceMass, hz v, enorm_zero, zero_mul, ite_self, mul_zero]

/-- At birth a selected unary child has zero mass away from the second
request. At that request it reads the old predecessor with the exact
incoming-ratio difference. -/
theorem unaryBirthChildMass_cases
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) {s : Item5RemainderSlot} {R M : ℂ}
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unarySelectedRequests s 0 R M)
    (hz : ∀ i, (marked s).coefficient i = 0)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let A := addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked
    let E := addr.unarySelectedChildEquiv H K Γ Γ' mask g g' l x old new marked hk ha
    ∀ v : A.Ix, trimOccurrenceMass A F w W v = 0 ∨
      ∃ i : (old s).Ix, E v = ⟨1, i⟩ ∧
        trimOccurrenceMass A F w W v =
          ‖addr.wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
            (‖R‖ₑ * trimOccurrenceMass (old s) F w W i) := by
  intro A E v
  let links := item5WickLinks j addr.2.1.2.val
    (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x)
  have hnil : links = [] := List.length_eq_zero_iff.mp
    (List.length_ofFn.trans
      (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1)
  have hmass : trimOccurrenceMass A F w W v = ‖addr.wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
      trimOccurrenceMass (addressList old new marked none (unarySelectedRequests s 0 R M)) F w W (E v) := by
    have hE := addr.unarySelectedChildEquiv_heq H K Γ Γ' mask g g' l x old new marked hk ha v
    unfold A addressChildren at v ⊢
    dsimp only at v ⊢
    refine (unaryProductWithLinks_occurrenceMass_eq _ _ _ hnil F w W v).trans ?_
    apply congrArg (_ * ·)
    refine trimOccurrenceMass_eq_of_heq ?_ F w W hE.symm
    simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false, ha]
  rcases unaryBirthRequestMass_cases old new marked s R M hz F w W (E v) with hzero | ⟨i, hi, he⟩
  · left
    rw [hmass, hzero, mul_zero]
  · exact Or.inr ⟨i, hi, hmass.trans (congrArg (_ * ·) he)⟩

/-- A contracted positive unary child keeps the ratio request and the
inherited request. Its prescribed local coefficient is zero at the
contracted degree on both chronological sides. -/
theorem childRequests_selectedPositiveUnary_eq
    {D : KernelChart} {j : ℕ} {e : SourceWord} (he : e ≠ [])
    (d : JetKernelOneStepCanonicalSelfIndex) (v : Item5CenteredAddress d.datum.family e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular) (hk : v.2.2.2.2 = .inl 0) :
    let s := v.childSlot l x 0
    let ζ (G : Hist j) := if d.datum.mask 0 s.legs then (1 + KernelChart.z G)⁻¹ ^ (s.degree / 2) else 0
    v.childRequests (D := D) H K Γ Γ' d.datum.mask l x 0 =
      unarySelectedRequests s 0 (ζ K - ζ H) (ζ K) := by
  intro s ζ
  have hword : s.word = e := subword_fin_one _ _ _
  have hpos : s.word ≠ [] := fun h => he (hword.symm.trans h)
  have htot := d.datum.total_degree
  simp only [Fin.sum_univ_one] at htot
  change d.1 + 2 = d.datum.pairs + d.datum.pairs + d.datum.external at htot
  have hs : s.degree = d.1 + 2 := d.datum.length 0
  have hq : 0 < d.datum.pairs := d.pairs_pos
  have hret : 2 ≤ d.datum.external := d.datum.nonconstant
  have hn : s.degree ≠ 2 := by omega
  let z := jetKernelOneStepOccurrences v.2.2.1 l x
  have hL (G : Hist j) (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
      (Item5CenteredState.localState D).childPart G γ s.word .regular
        d.datum.family d.datum.mask 0 z (.inr ()) = 0 := by
    have hp := @Item5CenteredState.childPart_local_regular D j 0 d.datum.pairs d.datum.external
      G γ s.word hpos d.datum.family d.datum.mask 0 z
    refine hp.trans ?_
    have hz := localPrepared_eq_zero_at_contracted_degree (D := D) G γ s.word hpos hn s.legs s.positions
    change (if d.datum.mask 0 s.legs then
      (Item5CenteredState.localState D).prepared G γ s.word s.degree s.legs s.positions else 0) = 0
    rw [hz, ite_self]
  simp only [childRequests, hk, hc, ite_true, true_and]
  change [Item5ChildRequest.localTerm
      ((Item5CenteredState.localState D).childPart K Γ' s.word .regular d.datum.family
        d.datum.mask 0 z (.inr ()) -
        (Item5CenteredState.localState D).childPart H Γ s.word .regular d.datum.family
          d.datum.mask 0 z (.inr ())),
      .oldRemainder s (ζ K - ζ H), .markedRemainder s (ζ K)] = _
  rw [hL K Γ', hL H Γ, sub_self]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
