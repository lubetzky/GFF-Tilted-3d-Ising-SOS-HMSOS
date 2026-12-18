-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumnSum

import Mathlib.Tactic

/-! # The positive trim step on the actual inherited remainder -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The selected field occurrences below the marked remainder trim.
This is the actual simultaneous prefix with the two chronological
sides and its inherited or fresh marked occurrence. -/
noncomputable def markedTrimInput (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (r : Item5RemainderSlot) : Item5AddressFamily :=
  X.addressFieldChange Y j r (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)

/-- The predecessor behind a positive trim column is transported
through the actual field address equivalence. -/
noncomputable def markedTrimInputTransport (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (X.markedTrimInput Y j) :=
  fun _ u r => (X.translateFieldChange Y j u (X.translateRemainder u j)
      (Y.translateRemainder u j) (X.translateRemainderChange Y u j) (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun s => (X.markedTrimInput Y j s).Ix)
      (r.atAnchor_eq_translate_zero u).symm))

/-- The actual recursive trim transports the field envelope and
bounds the original mass at every source pin. The sampler validity
fixes the trim constant before the pair, depth, source order, tag
activity and common cutoff. -/
theorem addressRemainderChange_positiveTrim_of_valid (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (X Y : Item5PrimitivePrefix D) (j : ℕ), D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop),
        0 < b →
        let t := infraredScale D.shell (j + 1)
        let s := infraredScale D.shell j
        let A := X.markedTrimInput Y j
        let pull := X.markedTrimInputTransport Y j
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ cap : ENNReal,
          Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5PositiveTrimRow (m := m) D j F A pull w κ b t) (K * cap) ∧
          ∀ u : Pt, item5SourceAddressMassAtPin
            (fun r => (X.addressRemainderChange Y (j + 1) r).cutoffMass F w) κ b t t m u ≤ K * cap := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X Y j hv F m b τ keep hb t s A pull w cap h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hgap : t ≤ s / 2 := (infraredScale_succ D.shell j).le
  have hc := hcolumns j hv b s hb hs hgap m (F.1.sourceTrim j)
  have hout := item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht hc h
  refine ⟨hout, fun u => ?_⟩
  simp only [addressRemainderChange_succ_eq_trimFamily]
  exact item5TrimFamily_massAtPin_le_of_columnMass D j F A pull w κ b s t hb ht hc h u

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
