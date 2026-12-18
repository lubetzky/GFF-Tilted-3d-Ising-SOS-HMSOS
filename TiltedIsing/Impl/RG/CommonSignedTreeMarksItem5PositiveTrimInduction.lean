-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonicalEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimStep

/-! # Positive trim transport in the marked remainder induction -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Both descriptions of the marked successor use the same trim columns
and the same recursive predecessor translations. -/
theorem markedTrim_occurrenceTransport (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m) :
    let A s := X.addressFieldChange Y j s (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
    let h := X.translateFieldChange Y j u (X.translateRemainder u j)
      (Y.translateRemainder u j) (X.translateRemainderChange Y u j)
    D.item5PositiveAddressTransport.marked X Y (j + 1) m u r =
      ((r.atAnchor 0).translateTrimAddresses D j h).trans
        (Equiv.cast (congrArg (fun s => (s.trimFamily D j A).Ix)
          (r.atAnchor_eq_translate_zero u).symm)) := by
  rfl

/-- The column estimate on the actual marked field input supplies an
envelope at the canonical successor indices of the induction. -/
theorem addressRemainderChange_canonicalTrim_env_of_valid (D : KernelChart) :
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
        ∀ cap : ENNReal, Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
            (D.item5PositiveAddressTransport.marked X Y (j + 1) m) F w κ b t t) (K * cap) := by
  obtain ⟨κ₀, hκ₀, htrim⟩ := addressRemainderChange_positiveTrim_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, htrim⟩ := htrim κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X Y j hv F m b τ keep hb t s A pull w cap h
  have hout := (htrim X Y j hv F m b τ keep hb cap h).1
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D j A
    (fun u => X.translateFieldChange Y j u (X.translateRemainder u j)
      (Y.translateRemainder u j) (X.translateRemainderChange Y u j))
    F w κ b t hout

/-- On either untouched side, the same trim-column estimate applies
to the actual field recursion and its canonical successor indices. -/
theorem addressRemainder_canonicalTrim_env_of_valid (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ (X : Item5PrimitivePrefix D) (j : ℕ), D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop),
        0 < b →
        let t := infraredScale D.shell (j + 1)
        let s := infraredScale D.shell j
        let A r := X.addressField j r (X.addressRemainder j)
        let pull : Item5RelativeOccurrenceTransport A := fun _ u r =>
          (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
            (Equiv.cast (congrArg (fun s => (A s).Ix) (r.atAnchor_eq_translate_zero u).symm))
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ cap : ENNReal, Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
            (D.item5PositiveAddressTransport.remainder X (j + 1) m) F w κ b t t) (K * cap) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro X j hv F m b τ keep hb t s A pull w cap h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns j hv b s hb hs (infraredScale_succ D.shell j).le m (F.1.sourceTrim j)
  have hout := item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht hc h
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D j A
    (fun u => X.translateField j u (X.translateRemainder u j)) F w κ b t hout

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
