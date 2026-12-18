-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickFieldEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldParts

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # Carry and Wick occurrences in the marked sampler input -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sigmaCongrRight_trans_cast_apply {S ι : Type} {I : ι → S → Type}
    {x y z : S} (h : y = z) (e : ∀ i, I i x ≃ I i y) (i : ι) (v : I i x) :
    ((Equiv.sigmaCongrRight e).trans (Equiv.cast (congrArg (fun s => Σ i, I i s) h))) ⟨i, v⟩ =
      ⟨i, Equiv.cast (congrArg (I i) h) (e i v)⟩ := by
  subst z
  rfl

private theorem Env.of_boolFibres {P R : Type} {I : R → Bool → Type}
    {row : P → (Σ r, Σ c, I r c) → ENNReal} {C : Bool → ENNReal}
    (h : ∀ c, Env (fun u (v : Σ r, I r c) => row u ⟨v.1, c, v.2⟩) (C c)) :
    Env row (C false + C true) := by
  choose B hB hsum using h
  refine ⟨fun v => B v.2.1 ⟨v.1, v.2.2⟩, fun u v => hB v.2.1 u ⟨v.1, v.2.2⟩, ?_⟩
  let e : (Σ r, Σ c, I r c) ≃ (Σ c, Σ r, I r c) :=
    ⟨fun v => ⟨v.2.1, v.1, v.2.2⟩, fun v => ⟨v.2.1, v.1, v.2.2⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  calc
    _ = ∑' v : Σ c, Σ r, I r c, B v.1 v.2 := e.tsum_eq _
    _ = ∑' c, ∑' v, B c v := ENNReal.tsum_sigma' _
    _ ≤ _ := by
      rw [tsum_fintype, Fintype.sum_bool, add_comm (C false) (C true)]
      exact add_le_add (hsum true) (hsum false)

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem markedTrimInputTransport_apply (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m) (c : Bool)
    (v : (X.markedFieldPart Y j c (r.atAnchor 0)).Ix) :
    X.markedTrimInputTransport Y j m u r ⟨c, v⟩ =
      ⟨c, X.markedFieldPartTransport Y j c m u r v⟩ := by
  cases c <;>
    exact sigmaCongrRight_trans_cast_apply (I := fun c p => (X.markedFieldPart Y j c p).Ix)
      (r.atAnchor_eq_translate_zero u).symm (fun c => X.translateMarkedFieldPart Y j u c (r.atAnchor 0)) _ v

private theorem markedTrimInput_row_eq_part (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m) (c : Bool)
    (v : (X.markedFieldPart Y j c (r.atAnchor 0)).Ix) :
    item5RelativeOccurrenceRow (X.markedTrimInput Y j) (X.markedTrimInputTransport Y j m)
        F w κ b s t u ⟨r, c, v⟩ =
      item5RelativeOccurrenceRow (X.markedFieldPart Y j c) (X.markedFieldPartTransport Y j c m)
        F w κ b s t u ⟨r, v⟩ := by
  change Item5RemainderSlot.trimOccurrenceMass _ F w (r.weight κ b s t u)
      (X.markedTrimInputTransport Y j m u r ⟨c, v⟩) = _
  rw [markedTrimInputTransport_apply]
  have h := Item5CenteredAddress.bindUniv_occurrenceMass
    (fun k => X.markedFieldPart Y j k (r.atAnchor u)) F w (r.weight κ b s t u)
    ⟨c, X.markedFieldPartTransport Y j c m u r v⟩
  exact h

/-- The two Wick arity bounds and the carry bound control the entire
marked input to the sampler on the same complete-label cutoff. -/
theorem markedTrimInput_env_of_arityEnvelopes_and_carry
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (carry unary branch : ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let T := D.item5PositiveAddressTransport
    Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t) carry →
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
      (T.wick X Y j true m) F w κ b s t) unary →
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
      (T.wick X Y j false m) F w κ b s t) branch →
    Env (item5RelativeOccurrenceRow (X.markedTrimInput Y j)
      (X.markedTrimInputTransport Y j m) F w κ b s t) (carry + (unary + branch)) := by
  intro s t T hCarry hUnary hBranch
  let C : Bool → ENNReal
    | false => carry
    | true => unary + branch
  have hWick := X.addressFieldMarks_env_of_arityEnvelopes Y j m F w κ b unary branch hUnary hBranch
  refine @Env.of_boolFibres Pt (Item5RelativeSourceSlot m)
    (fun r c => (X.markedFieldPart Y j c (r.atAnchor 0)).Ix)
    (item5RelativeOccurrenceRow (X.markedTrimInput Y j) (X.markedTrimInputTransport Y j m) F w κ b s t)
    C fun c => ?_
  have H : Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j c)
      (X.markedFieldPartTransport Y j c m) F w κ b s t) (C c) := by
    cases c
    · exact hCarry
    · exact hWick
  exact H.of_le (fun u v => (X.markedTrimInput_row_eq_part Y j m F w κ b s t u v.1 c v.2).le) le_rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
