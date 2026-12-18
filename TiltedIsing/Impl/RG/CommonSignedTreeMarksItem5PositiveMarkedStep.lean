-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedCarry

import Mathlib.Tactic

/-! # Sharp carry and general trim in the same positive-shell step -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Keep the other original marked field occurrences after reserving
the inherited carry for its sharp scale estimate. -/
noncomputable def markedNonInheritedTrimInput (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Item5AddressFamily :=
  let A := X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)
  { A with select := fun F => A.select F \ (X.markedInheritedTrimInput Y j p).select F }

private theorem ite_mem_eq_add_sdiff {I : Type}
    (original carry : Finset I) (i : I) (hcarry : carry ⊆ original) (v : ENNReal) :
    (if i ∈ original then v else 0) =
      (if i ∈ carry then v else 0) + (if i ∈ original \ carry then v else 0) := by
  by_cases hi : i ∈ carry
  · simp only [hi, hcarry hi, Finset.mem_sdiff, not_true_eq_false, and_false,
      ite_true, ite_false, add_zero]
  · simp only [hi, Finset.mem_sdiff, not_false_eq_true, and_true, ite_false, zero_add]

private theorem markedPositiveTrimRow_eq_add (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) :
    let A p := X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let h := X.markedInheritedTrimInputTransport Y j
    ∀ o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      item5PositiveTrimRow D j F A h w κ b t u o =
        item5PositiveTrimRow D j F (X.markedInheritedTrimInput Y j) h w κ b t u o +
        item5PositiveTrimRow D j F (X.markedNonInheritedTrimInput Y j) h w κ b t u o := by
  intro A h o
  let p := (o.1.input D j).atAnchor u
  let i := h m u (o.1.input D j) o.2
  unfold item5PositiveTrimRow
  dsimp only
  exact ite_mem_eq_add_sdiff ((A p).select F) ((X.markedInheritedTrimInput Y j p).select F)
    i (X.markedInheritedTrimInput_select_subset Y j p F) _

/-- Assemble a positive marked successor with the sharp inherited
carry reserve and the general sampler bound on the remaining field
occurrences. Both estimates are applied on the same original cutoff. -/
theorem markedRemainder_env_of_predecessor_and_nonInherited (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (X Y : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial) (_hY : SourceLaw Y.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let t := infraredScale D.shell (j + 2)
        let s := infraredScale D.shell (j + 1)
        let A := X.addressRemainderChange Y (j + 1)
        let T := D.item5PositiveAddressTransport
        ∀ carried other : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.marked X Y (j + 1) m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.markedNonInheritedTrimInput Y (j + 1))
            (X.markedInheritedTrimInputTransport Y (j + 1) m) F w κ b s t) other →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 2))
            (T.marked X Y (j + 2) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * other) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X Y hX hY j hv F m b ℓ w hb hℓ₀ hℓ hz t s A T carried other hCarry hOther
  let k := j + 1
  let M p := X.addressFieldChange Y k p (X.addressRemainder k) (Y.addressRemainder k) A
  let I := Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) M
  let pull := X.markedInheritedTrimInputTransport Y k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns k hv b s hb hs (infraredScale_succ D.shell k).le m (F.1.sourceTrim k)
  have hLeft := X.markedInheritedTrimRow_env_of_predecessor Y hX hY j m F w κ b ℓ
    hκ.le hb hℓ₀ hℓ hz hCarry
  have hRight := item5PositiveTrimRow_env_of_columnMass D k F
    (X.markedNonInheritedTrimInput Y k) pull w κ b s t hb ht hc hOther
  have hL : Env (item5PositiveTrimRow D k F (X.markedInheritedTrimInput Y k) pull w κ b t :
      Pt → I → ENNReal) _ := hLeft
  have hR : Env (item5PositiveTrimRow D k F (X.markedNonInheritedTrimInput Y k) pull w κ b t :
      Pt → I → ENNReal) _ := hRight
  have hSelected : Env (item5PositiveTrimRow D k F M pull w κ b t : Pt → I → ENNReal) _ :=
    (hL.add hR).of_le (fun u o => (X.markedPositiveTrimRow_eq_add Y k m F w κ b t u o).le) le_rfl
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D k M
    (fun u => X.translateFieldChange Y k u (X.translateRemainder u k)
      (Y.translateRemainder u k) (X.translateRemainderChange Y u k)) F w κ b t hSelected

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
