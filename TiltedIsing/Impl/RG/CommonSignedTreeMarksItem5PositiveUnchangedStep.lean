-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedCarryColumns

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedStep

/-! # Sharp carry and the remaining untouched trim inputs -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The original local and Wick occurrences after selecting the
normalized predecessor for its sharp carry bound. -/
noncomputable def nonCarryTrimInput (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Item5AddressFamily :=
  let A := X.addressField j p (X.addressRemainder j)
  { A with select := fun F => A.select F \ (X.inheritedCarryTrimInput j p).select F }

private theorem positiveTrimRow_eq_add (X : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) :
    let A p := X.addressField j p (X.addressRemainder j)
    let h := X.inheritedCarryTrimInputTransport j
    ∀ o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A,
      item5PositiveTrimRow D j F A h w κ b t u o =
        item5PositiveTrimRow D j F (X.inheritedCarryTrimInput j) h w κ b t u o +
        item5PositiveTrimRow D j F (X.nonCarryTrimInput j) h w κ b t u o := by
  intro A h o
  let p := (o.1.input D j).atAnchor u
  let i := h m u (o.1.input D j) o.2
  unfold item5PositiveTrimRow
  dsimp only
  exact ite_mem_eq_add_sdiff ((A p).select F) ((X.inheritedCarryTrimInput j p).select F)
    i (X.inheritedCarryTrimInput_select_subset j p F) _

/-- Assemble a positive untouched successor with the sharp inherited
carry reserve and the general sampler bound on the remaining field
occurrences. Both estimates are applied on the same original cutoff. -/
theorem remainder_env_of_predecessor_and_nonCarry (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (X : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(X.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let t := infraredScale D.shell (j + 2)
        let s := infraredScale D.shell (j + 1)
        let A := X.addressRemainder (j + 1)
        let T := D.item5PositiveAddressTransport
        ∀ carried other : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.remainder X (j + 1) m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.nonCarryTrimInput (j + 1))
            (X.inheritedCarryTrimInputTransport (j + 1) m) F w κ b s t) other →
          Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 2))
            (T.remainder X (j + 2) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * other) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X hX j hv F m b ℓ w hb hℓ₀ hℓ hz t s A T carried other hCarry hOther
  let k := j + 1
  let M p := X.addressField k p A
  let I := Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) M
  let pull := X.inheritedCarryTrimInputTransport k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns k hv b s hb hs (infraredScale_succ D.shell k).le m (F.1.sourceTrim k)
  have hLeft := X.inheritedCarryTrimRow_env_of_predecessor hX j m F w κ b ℓ
    hκ.le hb hℓ₀ hℓ hz hCarry
  have hRight := item5PositiveTrimRow_env_of_columnMass D k F
    (X.nonCarryTrimInput k) pull w κ b s t hb ht hc hOther
  have hL : Env (item5PositiveTrimRow D k F (X.inheritedCarryTrimInput k) pull w κ b t :
      Pt → I → ENNReal) _ := hLeft
  have hR : Env (item5PositiveTrimRow D k F (X.nonCarryTrimInput k) pull w κ b t :
      Pt → I → ENNReal) _ := hRight
  have hSelected : Env (item5PositiveTrimRow D k F M pull w κ b t : Pt → I → ENNReal) _ :=
    (hL.add hR).of_le (fun u o => (X.positiveTrimRow_eq_add k m F w κ b t u o).le) le_rfl
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D k M
    (fun u => X.translateField k u (X.translateRemainder u k)) F w κ b t hSelected

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
