-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeRestored

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeCovariance
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickChildMass

/-! # Covariance marks on the original inherited branch cutoff -/

public section

open scoped ENNReal
open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

private theorem Item5CenteredAddress.wickFactor_covariance_eq_zero
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin v.2.1.1.val.toList.length ⊕
      (Fin (q - v.2.1.1.val.toList.length) × Fin (q - v.2.1.1.val.toList.length)))
    (hk : v.2.2.2.2 = .inr k) :
    v.wickFactor (D := D) H H Γ Γ mask g g l x = 0 := by
  have hentry {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
      item5IntegratedEntry B B i j = 0 := by
    cases d with
    | zero => exact i.elim0
    | succ d => simp [item5IntegratedEntry, jetGramEntryMark]
  unfold wickFactor
  simp only [hk]
  rcases k with i | ⟨i, k⟩
  · simp only [item5WickMarkCovarianceFactor, item5ProductMark, sub_self, mul_zero, zero_mul,
      MeasureTheory.integral_zero]
  · simp only [item5WickMarkCovarianceFactor, hentry, mul_zero, zero_mul,
      MeasureTheory.integral_zero]

private theorem Item5CenteredAddress.trimOccurrenceMass_inheritedCovariance_eq_zero_of_current
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (hh : H (Fin.last j) = K (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hΓ : Γ = Γ')
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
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
    have he := addr.wickFactor_covariance_eq_zero (D := D) H Γ mask g l x k hk
    simp only [B, Item5CenteredAddress.addressChildren, Item5AddressFamily.withWickLinks,
      Item5AddressFamily.scale, hfactor, he, zero_mul]
  change trimOccurrenceMass B F w W v = 0
  simp only [trimOccurrenceMass, hz, enorm_zero, zero_mul, mul_zero, ite_self]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sourceWickProbeMass_covariance_eq_zero_of_current
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (p : Item5RemainderSlot)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (hcov : ∃ k, v.1.2.2.2.2.2 = .inr k)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    X.sourceWickProbeMass Y F j false p v w W = 0 := by
  rcases v with ⟨⟨c, a⟩, i⟩
  unfold sourceWickProbeMass
  split
  · obtain ⟨k, hk⟩ := hcov
    exact a.trimOccurrenceMass_inheritedCovariance_eq_zero_of_current (D := D) (j := j)
      (fun i => X.history i.val) (fun i => Y.history i.val) hh (X.source j) (Y.source j) hΓ
      c.datum.mask (X.paired j).value (Y.paired j).value hg
      (fun i => p.legs (Fin.cast c.external_eq i)) (fun i => p.positions (Fin.cast c.external_eq i))
      k hk (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F w W i
  · rfl

/-- At an inherited shell the original branching row vanishes on every
covariance mark. The statement keeps the complete label, exterior average,
recursive occurrence and common cutoff. It holds for every segment and tag weight. -/
theorem relativeWickBranchOccurrenceRow_eq_zero_of_covariance_of_current
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (r : Item5RelativeSourceSlot m)
    (π : Equiv.Perm (Fin (r.atAnchor 0).degree))
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value) :
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    ∀ (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p),
      (∃ k, v.1.2.2.2.2.2 = .inr k) →
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ),
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
          (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u
            ⟨r, ⟨π, v⟩⟩ = 0 := by
  intro p v hcov u F w κ b s t
  let ho := X.translateRemainder u j
  let hn := Y.translateRemainder u j
  let hm := X.translateRemainderChange Y u j
  let moved := translateFieldMarksFiber X Y j u p ho hn hm v
  have hlabel := X.translateFieldMarksFiber_label Y j u p ho hn hm v
  have hcov' : ∃ k, moved.1.2.2.2.2.2 = .inr k := by
    rw [hlabel]
    exact v.1.translateEquiv_isCovariance u hcov
  have hmass := X.sourceWickProbeMass_covariance_eq_zero_of_current Y j
    (p.translateSources u) hh hΓ hg moved hcov' F w (r.weight κ b s t u)
  have hrow := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m false r u F w κ b s t π v
  have join {a b c : ENNReal} (h : a = b * c) (hc : c = 0) : a = 0 := by
    rw [h, hc, mul_zero]
  with_reducible exact join hrow hmass

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
