-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldOccurrenceProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderSmallSector

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearOccurrenceProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SingletonProductionLimit
import Mathlib.Tactic

/-! # Simultaneous ordinary and sourced exhaustion on the common cutoffs -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- A single shell induction advances the ordinary and sourced production
limits on the original cutoff filter. Its input is the one-sided
occurrence bounds through the observed depth, with the field and trim
envelopes evaluated at the same predecessors. -/
theorem tendsto_centeredPrefix_of_occurrenceEnvelopes
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ κ, 0 < κ → κ ≤ rate →
      ∀ b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (τ : ℝ), 0 ≤ τ → ∀ J,
      ∀ (O A L : ℕ → ENNReal) (C W : ℕ → ℕ → ENNReal),
      (∀ j ≤ J, O j < ⊤) → (∀ j ≤ J, A j < ⊤) → (∀ j ≤ J, L j < ⊤) →
      (∀ j ≤ J, ∀ m, C j m < ⊤) → (∀ j ≤ J, ∀ m, W j m < ⊤) →
      let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
      (∀ j ≤ J, D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R,
        Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)) →
      (∀ j ≤ J, ∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F weight)
          κ b (infraredScale D.shell j) (infraredScale D.shell j) ≤ O j) →
      (∀ j ≤ J, ∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ A j) →
      (∀ j ≤ J, ∀ m F, Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C j m)) →
      (∀ j ≤ J, ∀ m F, Env (item5RelativeOccurrenceRow
        (fun p => B.addressFieldRows j p (B.addressRemainder j))
        (B.fieldRowsTransport j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (W j m)) →
      (∀ j ≤ J, let A (p : Item5RemainderSlot) := B.addressField j p (B.addressRemainder j)
        let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
          (B.translateField j u (B.translateRemainder u j) (r.atAnchor 0)).trans
            (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
        ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F weight κ b
          (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (L j)) →
      ∀ j ≤ J + 1,
        (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
          Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) ∧
        (∀ e n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source e n l x)
          Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j e n l x))) := by
  obtain ⟨rate, hrate, hOrdinary⟩ := tendsto_centeredOrdinary_succ_of_cutoffMass D hValid
  refine ⟨rate, hrate, ?_⟩
  intro κ hκ hκrate b hb B τ hτ J O A L C W hO hA hL hC hW weight hShell hOrd hField
    hRem hRows hCarry j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ _ _ => tendsto_const_nhds, fun _ _ _ _ => tendsto_const_nhds⟩
  | succ j ih =>
    intro hj
    have hj' : j ≤ J := Nat.le_of_succ_le_succ hj
    obtain ⟨ho, hs⟩ := ih (hj'.trans (Nat.le_succ _))
    refine ⟨hOrdinary κ hκ hκrate j b hb B τ hτ (O j) (A j) (hO j hj') (hA j hj')
      (hShell j hj') (hOrd j hj') (hField j hj') ho hs, ?_⟩
    have hNorm := (B.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
      ho (hOrd j hj')).trans_lt (hO j hj')
    obtain ⟨c₁, cΓ, R, hS⟩ :
        ∃ c₁ cΓ R, D.loc = .sine → j ≠ 0 →
          Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R) := by
      by_cases h : D.loc = .sine ∧ j ≠ 0
      · obtain ⟨c₁, cΓ, R, S⟩ := hShell j hj' h.1 h.2
        exact ⟨c₁, cΓ, R, fun _ _ => S⟩
      · exact ⟨0, 0, 0, fun hD hj => (h ⟨hD, hj⟩).elim⟩
    intro e n l x
    change Tendsto (fun F : Item5Cutoff =>
      Item5Observation.finite B F.1 F.2 j (.remainder e n l x))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j (.remainder e n l x)))
    rcases e with ⟨e, f⟩
    cases f with
    | nil =>
      have hscale : infraredScale D.shell (j + 1) ≤ infraredScale D.shell j := by
        rw [infraredScale_succ]
        have hs₀ : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
        linarith
      exact B.tendsto_singletonRemainder_of_fieldLimit_and_occurrenceEnvelopes j hValid
        e κ b (infraredScale D.shell j) hκ (zero_lt_one.trans_le hb) hscale hτ (hL j hj') (hCarry j hj')
        (B.tendsto_singletonField_of_predecessorEnvelopes hValid j e hκ.le (zero_lt_one.trans_le hb)
          hτ (hC j hj' 0) (hW j hj' 0) hS ho hs hNorm (hRem j hj' 0) (hRows j hj' 0)) n l x
    | cons f fs =>
      by_cases hn : n < 2
      · exact tendsto_const_nhds.congr fun F =>
          (Item5Observation.finiteRemainder_eq_production_of_degree_lt_two
            B F j (e, f :: fs) hn l x).symm
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 :=
          ⟨n - 2, (Nat.sub_add_cancel (Nat.le_of_not_gt hn)).symm⟩
        apply Item5Observation.tendsto_finiteRemainder_of_fieldLimit B j (e, f :: fs)
          (List.cons_ne_nil f fs) (k + 2) l x
        exact (B.tendsto_field_and_hasSum_of_occurrenceEnvelopes hValid j (e, f :: fs) l x
          hκ.le (zero_lt_one.trans_le hb) hτ hS ho hs hNorm (C j) (fun m _ => hC j hj' m)
          (fun m _ => hRem j hj' m) (hW j hj' (f :: fs).length) (hRows j hj' (f :: fs).length)).1

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
