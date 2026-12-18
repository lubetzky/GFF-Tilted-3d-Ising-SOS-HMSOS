-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

/-! # Restore the outer cutoff of a positive Wick occurrence -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem exteriorProbe_enorm_of_nonempty (s : Item5RemainderSlot) (hs : s.word ≠ [])
    (π : Equiv.Perm (Fin s.degree)) :
    ‖(s.exteriorProbe D π).weight‖ₑ = (s.degree.factorial : ENNReal)⁻¹ := by
  rcases s with ⟨_ | ⟨e, es⟩, n, l, x⟩
  · exact (hs rfl).elim
  change ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)‖ₑ = _
  have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [enorm_mul, hsign, mul_one, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero n)]
  simp [enorm]

/-- A selected positive-source Wick occurrence pays the exterior
factorial once. The inner mass keeps the gate at its complete probe. -/
theorem sourceWickAddresses_slot_gatedMass_pos
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (s : Item5RemainderSlot) (hs : s.word ≠ []) (a : (X.sourceWickAddresses Y j unary s).Ix)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    trimOccurrenceMass (X.sourceWickAddresses Y j unary s) F w W a =
      (s.degree.factorial : ENNReal)⁻¹ *
        X.sourceWickProbeMass Y F j unary (s.exteriorProbe D a.1).slot a.2 w W := by
  rcases a with ⟨π, v⟩
  have he := X.sourceWickAddresses_slot_gatedMass Y F j unary s π v w W
  have hw := exteriorProbe_enorm_of_nonempty (D := D) s hs π
  rw [hw] at he
  exact he

/-- Factor the exterior average at the transported occurrence before
moving its complete label and child to the inner probe. -/
theorem sourceWickAddresses_translated_factor_at
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (t : Pt) (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (π : Equiv.Perm (Fin n))
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
    let p := (s.exteriorProbe D π).slot
    ∀ (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p),
    let s' := s.translateSources t
    let a := X.translateSourceWickAddresses Y j unary t s ⟨π, v⟩
    trimOccurrenceMass (X.sourceWickAddresses Y j unary s') F w W a =
      (s'.degree.factorial : ENNReal)⁻¹ *
        X.sourceWickProbeMass Y F j unary (s'.exteriorProbe D a.1).slot a.2 w W := by
  intro s p v s' a
  have hs' : s'.word ≠ [] := by
    change (e.1 :: e.2).map (fun f => item5SourceAt (anchor f + t) f.2) ≠ []
    exact List.cons_ne_nil _ _
  exact X.sourceWickAddresses_slot_gatedMass_pos Y F j unary s' hs' a w W

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
