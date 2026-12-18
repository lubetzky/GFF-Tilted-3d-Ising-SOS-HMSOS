-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRow

import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # The two displaced sites of an incoming sine child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem occurrences_update {q n : ℕ} (z : Fin (q + q) → JetLeg × Pt)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (q + q)) (u : Pt) :
    jetKernelOneStepOccurrences (Function.update z i ((z i).1, u)) α x =
      Function.update (jetKernelOneStepOccurrences z α x) (Fin.castAdd n i) ((z i).1, u) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [jetKernelOneStepOccurrences, Fin.append_left]
    by_cases h : j = i
    · subst j
      simp
    · have hcast : Fin.castAdd n j ≠ Fin.castAdd n i :=
        fun he => h ((Fin.castAddEmb n).injective he)
      rw [Function.update_of_ne h, Function.update_of_ne hcast, Fin.append_left]
  · have hne : Fin.natAdd (q + q) j ≠ Fin.castAdd n i := by
      intro he
      have hn := congrArg Fin.val he
      change q + q + j.val = i.val at hn
      have hi := i.isLt
      omega
    simp only [jetKernelOneStepOccurrences, Function.update_of_ne hne, Fin.append_right]

/-- A child of a connected branching row has a contracted occurrence.
For a sine child this leaves the other occurrence available as the
fixed anchor. The result is on slots, so it is independent of site
coincidences. -/
theorem wickHistory_exists_contracted_childSlot {r q n : ℕ}
    [Nontrivial (Fin (r + 1))]
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (child : Fin (r + 1)) :
    ∃ (i : Fin (q + q)) (j : Fin (a.words child).length),
      (a.words child).get j = Fin.castAdd n i := by
  by_contra hn
  have howner (i : Fin (q + q)) : a.owner (Fin.castAdd n i) ≠ child := by
    intro hi
    apply hn
    refine ⟨i, ?_⟩
    rw [← hi]
    exact ⟨a.wordSlot _, a.get_wordSlot _⟩
  exact not_compatibleHistory_of_empty_vertex h.1.property a.blackVertex a.whiteVertex child
    (fun i => howner (Fin.castAdd q i)) (fun i => howner (Fin.natAdd q i))
    h.2.val (Finset.mem_filter.mp h.2.property).2

/-- The signed displacement sum of one ordered sine child in the
complete BBF row. Its other slot is held fixed and can be retained.
The statement applies to primitive sine leaves embedded in the
complete child word, including a scalar multiple from normalization. -/
theorem wickHistory_sum_sineChild_of_value
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt)
    (child : Fin (r + 1)) (i : Fin (q + q)) (j : Fin (a.words child).length)
    (hi : (a.words child).get j = Fin.castAdd n i)
    (anchor : Pt) (ω e : Fin 2) (d : ℂ) (moveBlack : Bool) :
    let z' (u : Pt) := Function.update z i ((z i).1, u)
    let full (u : Pt) := jetKernelOneStepOccurrences (z' u) α x
    let base := jetKernelOneStepOccurrences z α x
    let R (u : Pt) := renormalizedVertexBBFChannel a
      (jetKernelOneStepCovariance g (z' u)) h.1.val h.2.val
    let word (u : Pt) : Fin 2 → Pt := if moveBlack then ![u, anchor] else ![anchor, u]
    let T := ∏ v ∈ Finset.univ.erase child,
      K v (fun k => (base ((a.words v).get k)).1) (fun k => (base ((a.words v).get k)).2)
    (∀ u, K child (fun k => (full u ((a.words child).get k)).1)
      (fun k => (full u ((a.words child).get k)).2) =
        d * (sineSlope p ω e).value 2 (jetQuadraticWord ω JetMultiIndex.zero) (word u)) →
    (∑' u : Pt, jetKernelOneStepInputProduct a K (full u) * R u) =
      (T * d) * ((2 : ℂ)⁻¹ * Complex.I) *
        (if moveBlack then R (anchor - sineAxis e) - R (anchor + sineAxis e)
         else R (anchor + sineAxis e) - R (anchor - sineAxis e)) := by
  intro z' full base R word T hchild
  have hother (v : Fin (r + 1)) (hv : v ≠ child) (u : Pt) (k : Fin (a.words v).length) :
      full u ((a.words v).get k) = base ((a.words v).get k) := by
    change jetKernelOneStepOccurrences (Function.update z i ((z i).1, u)) α x _ = _
    rw [occurrences_update, Function.update_of_ne]
    intro he
    apply hv
    have h₁ := a.support v _ (List.get_mem _ k)
    have h₂ := a.support child _ (List.get_mem _ j)
    rw [he, ← hi] at h₁
    exact h₁.symm.trans h₂
  have hproduct (u : Pt) : jetKernelOneStepInputProduct a K (full u) =
      T * d * (sineSlope p ω e).value 2 (jetQuadraticWord ω JetMultiIndex.zero) (word u) := by
    unfold jetKernelOneStepInputProduct
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ child), hchild, ← mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro v hv
    simp only [hother v (Finset.mem_erase.mp hv).1]
  simp_rw [hproduct, mul_assoc (T * d), tsum_mul_left]
  cases moveBlack
  · simpa only [word, Bool.false_eq_true, ite_false, sineAxis] using
      congrArg ((T * d) * ·) (sineSlope_tsum_white p ω e anchor R)
  · simpa only [word, ite_true, sineAxis] using
      congrArg ((T * d) * ·) (sineSlope_tsum_black p ω e anchor R)

private theorem jetValue_cast {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {m n : ℕ} (h : m = n) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    K.value m (α ∘ Fin.cast h) (x ∘ Fin.cast h) = K.value n α x := by
  subst m
  rfl

/-- Match the hypothesis of the signed displacement identity to a
masked, jet-rescaled sine child in its ordered zero-jet word. -/
theorem wickSineChild_value_of_orderedSlots
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt)
    (child : Fin (r + 1)) (i : Fin (q + q)) (hlen : (a.words child).length = 2)
    (ω e : Fin 2) (d : ℂ) (s : ℝ) (moveBlack : Bool)
    (hK : K child = (sineSlope p ω e).smul d) :
    let base := jetKernelOneStepOccurrences z α x
    let tags := jetQuadraticWord ω JetMultiIndex.zero
    let slot (k : Fin 2) := (a.words child).get (Fin.cast hlen.symm k)
    let moving : Fin 2 := if moveBlack then 0 else 1
    let fixed : Fin 2 := if moveBlack then 1 else 0
    let anchor := (base (slot fixed)).2
    slot moving = Fin.castAdd n i →
    (∀ k, (base (slot k)).1 = tags k) →
    mask child (tags ∘ Fin.cast hlen) →
    ∀ u : Pt,
      let full := jetKernelOneStepOccurrences (Function.update z i ((z i).1, u)) α x
      let word : Fin 2 → Pt := if moveBlack then ![u, anchor] else ![anchor, u]
      jetKernelOneStepMaskedInput a mask (fun k => (K k).rescaleJets s) child
        (fun k => (full ((a.words child).get k)).1) (fun k => (full ((a.words child).get k)).2) =
        d * (sineSlope p ω e).value 2 tags word := by
  intro base tags slot moving fixed anchor hm ht hmask u full word
  have hfm : fixed ≠ moving := by cases moveBlack <;> decide
  have hinj : Function.Injective slot :=
    (a.word_nodup child).injective_get.comp (Fin.cast_injective _)
  have hsite (k : Fin 2) : (full (slot k)).2 = word k := by
    have hcases : k = moving ∨ k = fixed := by
      cases moveBlack <;> fin_cases k <;> simp [moving, fixed]
    change (jetKernelOneStepOccurrences (Function.update z i ((z i).1, u)) α x (slot k)).2 = _
    rw [occurrences_update]
    rcases hcases with rfl | rfl
    · rw [hm, Function.update_self]
      cases moveBlack <;> rfl
    · rw [Function.update_of_ne (fun he => hfm (hinj (he.trans hm.symm)))]
      cases moveBlack <;> rfl
  have htag (k : Fin 2) : (full (slot k)).1 = tags k := by
    change (jetKernelOneStepOccurrences (Function.update z i ((z i).1, u)) α x (slot k)).1 = _
    rw [occurrences_update]
    by_cases he : slot k = Fin.castAdd n i
    · rw [he, Function.update_self, ← ht k, he]
      simp [base, jetKernelOneStepOccurrences]
    · rw [Function.update_of_ne he]
      exact ht k
  have hl : (fun k => (full ((a.words child).get k)).1) = tags ∘ Fin.cast hlen := by
    funext k
    simpa [slot] using htag (Fin.cast hlen k)
  have hx : (fun k => (full ((a.words child).get k)).2) = word ∘ Fin.cast hlen := by
    funext k
    simpa [slot] using hsite (Fin.cast hlen k)
  rw [hl, hx, jetKernelOneStepMaskedInput, ite_eq_left hmask, hK, jetValue_cast]
  have hzero : jetWordOrder tags = 0 := by
    simp [tags, jetWordOrder, jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order]
  change (s : ℂ) ^ jetWordOrder tags *
    ((sineSlope p ω e).smul d).value 2 tags word = _
  simp [hzero, JetKernel.smul]

/-- The literal masked sine child contributes its signed central
difference to the full BBF row. The other slot stays at its original
site, including when it belongs to the retained word. No position
coincidences on any other slots affect the identity. -/
theorem wickHistory_sum_orderedSineChild
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (g : JetKernelOneStepPairingData p)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt)
    (child : Fin (r + 1)) (i : Fin (q + q)) (hlen : (a.words child).length = 2)
    (ω e : Fin 2) (d : ℂ) (s : ℝ) (moveBlack : Bool)
    (hK : K child = (sineSlope p ω e).smul d) :
    let base := jetKernelOneStepOccurrences z α x
    let tags := jetQuadraticWord ω JetMultiIndex.zero
    let slot (k : Fin 2) := (a.words child).get (Fin.cast hlen.symm k)
    let moving : Fin 2 := if moveBlack then 0 else 1
    let fixed : Fin 2 := if moveBlack then 1 else 0
    let anchor := (base (slot fixed)).2
    slot moving = Fin.castAdd n i →
    (∀ k, (base (slot k)).1 = tags k) →
    mask child (tags ∘ Fin.cast hlen) →
    let M := jetKernelOneStepMaskedInput a mask (fun k => (K k).rescaleJets s)
    let z' (u : Pt) := Function.update z i ((z i).1, u)
    let R (u : Pt) := renormalizedVertexBBFChannel a
      (jetKernelOneStepCovariance (jetKernelOneStepJetPairing s g.value) (z' u))
        h.1.val h.2.val
    let T := ∏ v ∈ Finset.univ.erase child,
      M v (fun k => (base ((a.words v).get k)).1) (fun k => (base ((a.words v).get k)).2)
    (∑' u : Pt, jetKernelOneStepInputProduct a M (jetKernelOneStepOccurrences (z' u) α x) * R u) =
      (T * d) * ((2 : ℂ)⁻¹ * Complex.I) *
        (if moveBlack then R (anchor - sineAxis e) - R (anchor + sineAxis e)
         else R (anchor + sineAxis e) - R (anchor - sineAxis e)) := by
  intro base tags slot moving fixed anchor hm ht hmask M
  exact wickHistory_sum_sineChild_of_value a h M (jetKernelOneStepJetPairing s g.value) α x z
    child i (Fin.cast hlen.symm moving) hm anchor ω e d moveBlack
    (wickSineChild_value_of_orderedSlots a mask K α x z child i hlen ω e d s moveBlack hK
      hm ht hmask)

end TiltedIsing.Impl.RG.Packet3
