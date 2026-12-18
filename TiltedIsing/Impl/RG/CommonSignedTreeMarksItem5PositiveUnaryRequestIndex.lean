-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryWindow
import Mathlib.Tactic

/-! # The inherited request of one selected unary occurrence -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}

/-- The three original requests of the inherited unary row, with its
marked predecessor in the third summand. -/
abbrev unaryInheritedRequests (s : Item5RemainderSlot) (z : ℂ) : List Item5ChildRequest :=
  [.localTerm 0, .oldRemainder s 0, .markedRemainder s z]

/-- Address the original third request without changing the predecessor
index. There is a separate index for each of the other two requests. -/
abbrev unaryInheritedMarkedIndex (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (z : ℂ) (i : (marked s).Ix) :
    (Item5ChildRequest.addressList old new marked none (unaryInheritedRequests s z)).Ix :=
  ⟨2, i⟩

/-- The two other requests are zero individually. The third request
carries the original predecessor, including its own cutoff and tags. -/
theorem unaryInheritedRequests_mass_cases
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (z : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal)
    (v : (Item5ChildRequest.addressList old new marked none (unaryInheritedRequests s z)).Ix) :
    (trimOccurrenceMass _ F w W v = 0 ∧
      v ∉ Set.range (unaryInheritedMarkedIndex old new marked s z)) ∨
      ∃ i : (marked s).Ix, v = unaryInheritedMarkedIndex old new marked s z i ∧
        trimOccurrenceMass _ F w W v = ‖z‖ₑ * trimOccurrenceMass (marked s) F w W i := by
  let R := unaryInheritedRequests s z
  let B (k : Fin 3) := Item5ChildRequest.addressFamily old new marked none (R.get k)
  change (Σ k : Fin 3, (B k).Ix) at v
  rcases v with ⟨k, v⟩
  have he := bindUniv_occurrenceMass B F w W ⟨k, v⟩
  fin_cases k
  · refine Or.inl ⟨he.trans ?_, ?_⟩
    · change trimOccurrenceMass (Item5AddressFamily.single 0) F w W v = 0
      simp [trimOccurrenceMass, Item5AddressFamily.single]
    · rintro ⟨i, hi⟩
      have h := congrArg Sigma.fst hi
      exact (by decide : (2 : Fin 3) ≠ 0) h
  · refine Or.inl ⟨he.trans ?_, ?_⟩
    · change trimOccurrenceMass ((old s).scale 0) F w W v = 0
      exact (scale_occurrenceMass (old s) 0 F w W v).trans (by simp only [enorm_zero, zero_mul])
    · rintro ⟨i, hi⟩
      have h := congrArg Sigma.fst hi
      exact (by decide : (2 : Fin 3) ≠ 1) h
  · exact Or.inr ⟨v, rfl, he.trans (scale_occurrenceMass (marked s) z F w W v)⟩

/-- At common current data a distinguished covariance occurrence
vanishes before the relative output sum, even if its child is selected. -/
theorem unaryCovariance_occurrence_eq_zero (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k) :
    let A := addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked
    ∀ v : A.Ix, trimOccurrenceMass A F w W v = 0 := by
  intro A v
  have hc : A.coefficient v = 0 := by
    change addr.wickFactor (D := D) H H Γ Γ mask g g l x * _ = _
    rw [addr.wickFactor_self_covariance_zero H Γ mask g l x k hk, zero_mul]
  simp [trimOccurrenceMass, hc]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
