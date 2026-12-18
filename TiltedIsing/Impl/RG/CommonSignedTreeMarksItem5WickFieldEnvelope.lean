-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickFieldSelection

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickOccurrenceMass

/-! # Relative envelopes for the complete marked Wick field -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The relative Wick address transport before restricting the arity. -/
noncomputable def markedWickTransport (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (fun p => X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)) :=
  fun _ u r =>
    (X.translateFieldMarks Y j u (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun p => (X.addressFieldMarks Y j p (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j)).Ix)
        (r.atAnchor_eq_translate_zero u).symm))

private theorem markedWickRelativeRow_eq_translatedMass (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A p := X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
    ∀ v : (A (r.atAnchor 0)).Ix,
      item5RelativeOccurrenceRow (m := m) A (X.markedWickTransport Y j m)
        F w κ b s t u ⟨r, v⟩ =
      Item5RemainderSlot.trimOccurrenceMass (A ((r.atAnchor 0).translateSources u))
        F w (r.weight κ b s t u)
        (X.translateFieldMarks Y j u (X.translateRemainder u j) (Y.translateRemainder u j)
          (X.translateRemainderChange Y u j) (r.atAnchor 0) v) := by
  intro A v
  let p := r.atAnchor 0
  let i := X.translateFieldMarks Y j u (X.translateRemainder u j) (Y.translateRemainder u j)
    (X.translateRemainderChange Y u j) p v
  let W := r.weight κ b s t u
  have hp : p.translateSources u = r.atAnchor u := (r.atAnchor_eq_translate_zero u).symm
  rw [relativeOccurrenceRow_trimOccurrenceMass]
  have htransport : X.markedWickTransport Y j m u r v =
      Equiv.cast (congrArg (fun x => (A x).Ix) hp) i := rfl
  rw [htransport]
  exact trimOccurrenceMass_cast_slot A hp F w W i

private theorem markedWickRelativeRow_le (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m)
    (v : (X.sourceWickAddresses Y j false (r.atAnchor 0)).Ix) :
    let A p := X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
    let T := D.item5PositiveAddressTransport
    item5RelativeOccurrenceRow (m := m) A (X.markedWickTransport Y j m) F w κ b s t u ⟨r, v⟩ ≤
      item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j true)
        (T.wick X Y j true m) F w κ b s t u ⟨r, v⟩ +
      item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j false)
        (T.wick X Y j false m) F w κ b s t u ⟨r, v⟩ := by
  intro A T
  let p := r.atAnchor 0
  let q := p.translateSources u
  let W := r.weight κ b s t u
  let i := X.translateSourceWickAddresses Y j false u p v
  have hl := X.relativeWickOccurrenceRow_eq_translatedMass Y j m true r u F w κ b s t v
  have hr := X.relativeWickOccurrenceRow_eq_translatedMass Y j m false r u F w κ b s t v
  have ho := X.markedWickRelativeRow_eq_translatedMass Y j m r u F w κ b s t v
  have h := X.addressFieldMarks_trimOccurrenceMass_le Y j q F w W i
  have combine {a b c a' b' c' : ENNReal}
      (ha : a = a') (hb : b = b') (hc : c = c') (h : a' ≤ b' + c') : a ≤ b + c :=
    ha.le.trans (h.trans_eq (congrArg₂ (· + ·) hb.symm hc.symm))
  dsimp only [translateSourceWickAddresses, i, p, q, W] at h hl hr ho
  exact combine ho hl hr h

/-- The full Wick envelope uses the original addresses and complete
labels. The unary and branching windows cover its selection. -/
theorem addressFieldMarks_env_of_arityEnvelopes
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (unary branch : ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let A p := X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
    let T := D.item5PositiveAddressTransport
    Env (item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j true)
      (T.wick X Y j true m) F w κ b s t) unary →
    Env (item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j false)
      (T.wick X Y j false m) F w κ b s t) branch →
    Env (item5RelativeOccurrenceRow (m := m) A (X.markedWickTransport Y j m) F w κ b s t)
      (unary + branch) := by
  intro s t A T hUnary hBranch
  let I := Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (r.atAnchor 0)).Ix
  let left : Pt → I → ENNReal :=
    item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j true) (T.wick X Y j true m) F w κ b s t
  let right : Pt → I → ENNReal :=
    item5RelativeOccurrenceRow (m := m) (X.sourceWickAddresses Y j false) (T.wick X Y j false m) F w κ b s t
  let out : Pt → I → ENNReal := item5RelativeOccurrenceRow (m := m) A (X.markedWickTransport Y j m) F w κ b s t
  have hAdd := @Env.add Pt I left right unary branch hUnary hBranch
  refine @Env.of_le Pt I out _ _ _ hAdd ?_ le_rfl
  rintro u ⟨r, v⟩
  exact X.markedWickRelativeRow_le Y j m F w κ b s t u r v

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
