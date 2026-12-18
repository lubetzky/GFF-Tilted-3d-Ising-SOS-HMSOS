-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnarySum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import Mathlib.Tactic

/-! # The precursor read by a positive-source unary covariance birth -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest

/-- On a positive word, the sole child product has the original ordered
requests at an untagged local slot. The child supplies every scale-labelled
link and every endpoint tag in the row. -/
theorem addressChildren_unary_positive_eq
    {D : KernelChart} {j q n : ℕ} {e : SourceWord} (he : e ≠ [])
    {f : GaussianOccurrenceFamily (Fin 1) (q + q + n)} (v : Item5CenteredAddress f e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (f.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    let B (i : Fin (0 + 1)) :=
      addressList old new marked none (v.childRequests (D := D) H K Γ Γ' mask l x i)
    v.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked =
      (Item5AddressFamily.product B).scale (v.wickFactor (D := D) H K Γ Γ' mask g g' l x) := by
  intro B
  let z := jetKernelOneStepOccurrences v.2.2.1 l x
  have hlinks : item5WickLinks j v.2.1.2.val (Prod.snd ∘ z) = [] :=
    List.length_eq_zero_iff.mp (List.length_ofFn.trans
      (renormalizedVertexBBF_residual_degree v.2.1.1.property v.2.1.2.val).1)
  have hnil (A : Item5AddressFamily) : A.withWickLinks [] = A := by cases A; rfl
  unfold addressChildren
  dsimp only
  rw [hlinks, hnil]
  apply congrArg (Item5AddressFamily.scale (v.wickFactor (D := D) H K Γ Γ' mask g g' l x))
  apply congrArg Item5AddressFamily.product
  funext i
  have hword : subword e v.1 i = e := @subword_fin_one e v.1 i
  simp only [hword, he, and_false, false_and, ite_false, B]

private theorem localPrepared_eq_zero_at_contracted_degree
    {D : KernelChart} {j n : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (he : e ≠ []) (hn : n ≠ 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (Item5CenteredState.localState D).prepared H Γ e n l x = 0 := by
  rcases e with _ | ⟨f, _ | ⟨g, gs⟩⟩
  · exact (he rfl).elim
  · rw [Item5CenteredState.prepared_singleton_localState]
    split <;> simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right hn]
  · simp [Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
      sourceRGRawNormalize, sourceRGRawAdd]

/-- A contracted positive-source self color has at least four incoming
fields. Its local source request therefore vanishes, and its only
possibly nonzero operand is the new-side remainder at the original slot. -/
theorem childRequests_unaryCovariance_eq_newRemainder
    {D : KernelChart} {j : ℕ} {e : SourceWord} (he : e ≠ [])
    (d : JetKernelOneStepCanonicalSelfIndex) (v : Item5CenteredAddress d.datum.family e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (k : Fin v.2.1.1.val.toList.length ⊕
      (Fin (d.datum.pairs - v.2.1.1.val.toList.length) ×
        Fin (d.datum.pairs - v.2.1.1.val.toList.length)))
    (hm : v.2.2.2.2 = .inr k) :
    let s := v.childSlot l x 0
    v.childRequests (D := D) H K Γ Γ' d.datum.mask l x 0 =
      [.localTerm 0, .newRemainder s
        (if d.datum.mask 0 s.legs then (1 + KernelChart.z K)⁻¹ ^ (s.degree / 2) else 0)] := by
  classical
  intro s
  have hword : s.word = e := subword_fin_one _ _ _
  have hpos : s.word ≠ [] := fun h => he (hword.symm.trans h)
  have hn : s.degree ≠ 2 := by
    have htot := d.datum.total_degree
    simp only [Fin.sum_univ_one] at htot
    change d.1 + 2 = d.datum.pairs + d.datum.pairs + d.datum.external at htot
    have hs : s.degree = d.1 + 2 := d.datum.length 0
    have hq : 0 < d.datum.pairs := d.pairs_pos
    have hret : 2 ≤ d.datum.external := d.datum.nonconstant
    have hcount : 2 < d.datum.pairs + d.datum.pairs + d.datum.external := by omega
    exact ne_of_gt ((hs.trans htot).symm ▸ hcount)
  have hL := localPrepared_eq_zero_at_contracted_degree (D := D) K Γ' s.word
    hpos hn s.legs s.positions
  simp only [childRequests, hm, hc, true_and]
  congr 2
  let z := jetKernelOneStepOccurrences v.2.2.1 l x
  change (Item5CenteredState.localState D).childPart K Γ' s.word .regular
    d.datum.family d.datum.mask 0 z (.inr ()) = 0
  have hpart := @Item5CenteredState.childPart_local_regular D j 0 d.datum.pairs d.datum.external
    K Γ' s.word hpos d.datum.family d.datum.mask 0 z
  have hif : (if d.datum.mask 0 s.legs then
      (Item5CenteredState.localState D).prepared K Γ' s.word s.degree s.legs s.positions else 0) = 0 := by
    rw [hL, ite_self]
  exact hpart.trans hif

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
