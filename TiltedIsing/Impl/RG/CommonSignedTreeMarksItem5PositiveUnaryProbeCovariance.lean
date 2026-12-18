-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeRestored

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryWindow
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # Covariance-only probes at a strictly inherited unary shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

private theorem Item5CenteredAddress.trimOccurrenceMass_covariance_eq_zero_of_current
    {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (hh : H (Fin.last j) = K (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hΓ : Γ = Γ')
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (hg : g = g')
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal)
    (v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix) :
    trimOccurrenceMass (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked)
      F w W v = 0 := by
  subst Γ'
  subst g'
  let B := addr.addressChildren (D := D) H K Γ Γ mask g g l x old new marked
  have hfactor : addr.wickFactor (D := D) H K Γ Γ mask g g l x =
      addr.wickFactor (D := D) H H Γ Γ mask g g l x := by
    simp only [Item5CenteredAddress.wickFactor,
      (Item5CenteredState.localState D).component_eq_of_last H K hh]
  have hz : B.coefficient v = 0 := by
    have he := addr.wickFactor_self_covariance_zero (D := D) H Γ mask g l x k hk
    simp only [B, Item5CenteredAddress.addressChildren, Item5AddressFamily.withWickLinks,
      Item5AddressFamily.scale, hfactor, he, zero_mul]
  change trimOccurrenceMass B F w W v = 0
  simp only [trimOccurrenceMass, hz, enorm_zero, zero_mul, mul_zero, ite_self]

private theorem Item5FieldRootAddress.translateEquiv_isCovariance
    {n : ℕ} {e : SourceWord} (t : Pt) (a : Item5FieldRootAddress n e)
    (h : ∃ k, a.2.2.2.2.2 = .inr k) :
    ∃ k, (Item5FieldRootAddress.translateEquiv e t a).2.2.2.2.2 = .inr k := by
  rcases a with ⟨c, owner, channel, center, comp, k⟩
  exact h

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- In a strictly inherited unary probe a covariance-only occurrence
has zero mass once the current data agree. The original gate and
the actual recursive index are allowed to vary independently. -/
theorem sourceWickProbeMass_unaryCovariance_eq_zero_of_current
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (p : Item5RemainderSlot)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (hcov : ∃ k, v.1.2.2.2.2.2 = .inr k)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    X.sourceWickProbeMass Y F j true p v w W = 0 := by
  rcases v with ⟨⟨c, a⟩, v⟩
  unfold sourceWickProbeMass
  split
  · rename_i hmem
    have hc : c.siblings = 0 := of_decide_eq_true (Finset.mem_filter.mp hmem).2
    cases c with
    | inr d =>
      exact (Nat.succ_ne_zero d.1 hc).elim
    | inl d =>
      obtain ⟨k, hk⟩ := hcov
      exact a.trimOccurrenceMass_covariance_eq_zero_of_current (D := D) (j := j)
        (fun i => X.history i.val) (fun i => Y.history i.val) hh (X.source j) (Y.source j) hΓ
        d.val.datum.mask (X.paired j).value (Y.paired j).value hg
        (fun i => p.legs (Fin.cast d.property i)) (fun i => p.positions (Fin.cast d.property i))
        k hk (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F w W v
  · rfl

/-- Transporting the original complete label preserves its covariance
mark. Its restored unary mass therefore vanishes at every anchor
when the current primitives agree. -/
theorem sourceWickProbeMass_translate_eq_zero_of_covariance_of_current
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (u : Pt) (p : Item5RemainderSlot)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (hcov : ∃ k, v.1.2.2.2.2.2 = .inr k)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    let moved := translateFieldMarksFiber X Y j u p ho hn hm v
    X.sourceWickProbeMass Y F j true (p.translateSources u) moved w W = 0 := by
  intro ho hn hm moved
  refine X.sourceWickProbeMass_unaryCovariance_eq_zero_of_current Y j (p.translateSources u)
    hh hΓ hg moved ?_ F w W
  have hlabel : moved.1 = Item5FieldRootAddress.translateEquiv p.word u v.1 :=
    X.translateFieldMarksFiber_label Y j u p ho hn hm v
  rw [hlabel]
  exact v.1.translateEquiv_isCovariance u hcov

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
