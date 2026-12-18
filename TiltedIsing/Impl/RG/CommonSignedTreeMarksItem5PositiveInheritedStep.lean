-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedStep

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # The entire inherited marked step on the common cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem nonInherited_carry_occurrenceMass_eq_zero (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.markedFieldPart Y j false p).Ix) :
    Item5RemainderSlot.trimOccurrenceMass (X.markedNonInheritedTrimInput Y j p)
      F w W ⟨false, v⟩ = 0 := by
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  have hk : H (Fin.last j) = K (Fin.last j) := hH
  have hz : KernelChart.z H = KernelChart.z K := congrArg Prod.snd hk
  let M := X.markedTrimInput Y j p
  let B := X.markedNonInheritedTrimInput Y j p
  rcases v with ⟨c, v⟩
  rcases c with _ | (k | _)
  · let i := X.markedCarryEmbed Y j p v
    have hi : i ∉ B.select F := by
      intro hs
      change i ∈ M.select F \ (X.markedInheritedTrimInput Y j p).select F at hs
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hs
      have hv := (X.markedCarryEmbed_mem_select Y j p F v).mp hp
      exact hn (Finset.mem_map_of_mem (X.markedCarryEmbed Y j p) hv)
    exact ite_eq_right hi
  · let i : B.Ix := ⟨false, .inr (.inl k), v⟩
    have hi : B.coefficient i = 0 := by
      change item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z K)⁻¹) k * (X.addressRemainder j p).coefficient v = 0
      rw [hz]
      simp only [item5ProductMark, sub_self, mul_zero, zero_mul]
    change Item5RemainderSlot.trimOccurrenceMass B F w W i = 0
    unfold Item5RemainderSlot.trimOccurrenceMass
    simp only [hi, enorm_zero, zero_mul, mul_zero, ite_self]
  · let i : B.Ix := ⟨false, .inr (.inr ()), v⟩
    have hi : B.coefficient i = 0 := by
      let L := Item5CenteredState.localState D
      change L.prepared K (Y.source j) p.word p.degree p.legs p.positions -
        L.prepared H (X.source j) p.word p.degree p.legs p.positions = 0
      rw [hΓ, L.prepared_eq_of_last H K hk, sub_self]
    change Item5RemainderSlot.trimOccurrenceMass B F w W i = 0
    unfold Item5RemainderSlot.trimOccurrenceMass
    simp only [hi, enorm_zero, zero_mul, mul_zero, ite_self]

private theorem nonInherited_relativeRow_le_original (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt)
    (v : Σ r : Item5RelativeSourceSlot m, (X.markedTrimInput Y j (r.atAnchor 0)).Ix) :
    item5RelativeOccurrenceRow (X.markedNonInheritedTrimInput Y j)
      (X.markedInheritedTrimInputTransport Y j m) F w κ b s t u v ≤
    item5RelativeOccurrenceRow (X.markedTrimInput Y j)
      (X.markedTrimInputTransport Y j m) F w κ b s t u v := by
  let p := v.1.atAnchor u
  let B := X.markedNonInheritedTrimInput Y j p
  let M := X.markedTrimInput Y j p
  let i := X.markedTrimInputTransport Y j m u v.1 v.2
  let W := v.1.weight κ b s t u
  change Item5RemainderSlot.trimOccurrenceMass B F w W i ≤
    Item5RemainderSlot.trimOccurrenceMass M F w W i
  unfold Item5RemainderSlot.trimOccurrenceMass
  split
  next hi =>
    have hm : i ∈ M.select F := (Finset.mem_sdiff.mp (show
      i ∈ M.select F \ (X.markedInheritedTrimInput Y j p).select F from hi)).1
    split
    next _ => exact le_rfl
    next hn => exact (hn hm).elim
  next _ => exact zero_le

/-- On inherited shells the two non-inherited carry marks have zero
coefficients. The rest of the complement is the original full Wick
family, so its two arity envelopes bound the complement. -/
theorem markedNonInheritedTrimInput_env_of_current (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (unary branch : ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let T := D.item5PositiveAddressTransport
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
      (T.wick X Y j true m) F w κ b s t) unary →
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
      (T.wick X Y j false m) F w κ b s t) branch →
    Env (item5RelativeOccurrenceRow (X.markedNonInheritedTrimInput Y j)
      (X.markedInheritedTrimInputTransport Y j m) F w κ b s t) (unary + branch) := by
  intro s t T hUnary hBranch
  let M := X.markedTrimInput Y j
  let B := X.markedNonInheritedTrimInput Y j
  let P := X.markedFieldPart Y j true
  let I := Σ r : Item5RelativeSourceSlot m, (P (r.atAnchor 0)).Ix
  let O := Σ r : Item5RelativeSourceSlot m, (M (r.atAnchor 0)).Ix
  let embed (v : I) : O := ⟨v.1, true, v.2⟩
  have hW : Env (item5RelativeOccurrenceRow P (X.markedFieldPartTransport Y j true m)
      F w κ b s t) (unary + branch) :=
    X.addressFieldMarks_env_of_arityEnvelopes Y j m F w κ b unary branch hUnary hBranch
  refine hW.fiber embed ?_
  rintro u ⟨r, c, v⟩
  cases c with
  | false =>
    change Item5RemainderSlot.trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)
      (X.markedTrimInputTransport Y j m u r ⟨false, v⟩) ≤ _
    rw [X.markedTrimInputTransport_apply Y j m u r false v,
      X.nonInherited_carry_occurrenceMass_eq_zero Y j hH hΓ]
    exact zero_le
  | true =>
    let a : I := ⟨r, v⟩
    have hle := X.nonInherited_relativeRow_le_original Y j m F w κ b s t u (embed a)
    have he := X.markedTrimInput_row_eq_part Y j m F w κ b s t u r true v
    exact hle.trans (he.le.trans (ENNReal.le_tsum (f := fun i : {i // embed i = embed a} =>
      item5RelativeOccurrenceRow P (X.markedFieldPartTransport Y j true m) F w κ b s t u i.val)
      ⟨a, rfl⟩))

/-- After a mark's birth, the sharp carry and the full inherited Wick
row give the actual successor estimate. The tagged and untagged
instances use the same constants and original cutoff. -/
theorem markedRemainder_inherited_env_of_predecessor_and_wick (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (X Y : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial) (_hY : SourceLaw Y.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      X.history (j + 1) = Y.history (j + 1) →
      X.source (j + 1) = Y.source (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let k := j + 1
        let t := infraredScale D.shell (k + 1)
        let s := infraredScale D.shell k
        let A := X.addressRemainderChange Y k
        let T := D.item5PositiveAddressTransport
        ∀ carried unary branch : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.marked X Y k m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y k true)
            (T.wick X Y k true m) F w κ b s t) unary →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y k false)
            (T.wick X Y k false m) F w κ b s t) branch →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (k + 1))
            (T.marked X Y (k + 1) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * (unary + branch)) := by
  obtain ⟨κ₀, hκ₀, hstep⟩ := markedRemainder_env_of_predecessor_and_nonInherited D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hstep⟩ := hstep κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X Y hX hY j hv hH hΓ F m b ℓ w hb hℓ₀ hℓ hz k t s A T carried unary branch hCarry hUnary hBranch
  exact hstep X Y hX hY j hv F m b ℓ w hb hℓ₀ hℓ hz carried (unary + branch) hCarry
    (X.markedNonInheritedTrimInput_env_of_current Y k m hH hΓ F w κ b unary branch hUnary hBranch)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
