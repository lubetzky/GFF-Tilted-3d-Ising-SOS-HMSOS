-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionNorm

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionStep

/-! # The ordinary production successor under the common cutoff bounds -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At each shell on either chart, the original ordinary remainder and
pretrim cutoff masses advance the ordinary production limit. The induction
uses the preceding ordinary and sourced coefficient limits on the same
filter and obtains the incoming ordinary norm from its own cutoff mass. -/
theorem tendsto_centeredOrdinary_succ_of_cutoffMass
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ κ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (τ : ℝ), 0 ≤ τ →
      ∀ remCap fieldCap : ENNReal, remCap < ⊤ → fieldCap < ⊤ →
      let s := infraredScale D.shell j
      (D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R,
        Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) →
      (∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True))) κ b s s ≤ remCap) →
      (∀ F : Item5Cutoff, Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b s (infraredScale D.shell (j + 1)) ≤ fieldCap) →
      (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) →
      (∀ f n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n l x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n l x))) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hstep⟩ := tendsto_centeredOrdinary_succ_of_centeredFieldLimit_eq D hValid
  refine ⟨rate, hrate, ?_⟩
  intro κ hκ hκrate j b hb B τ hτ remCap fieldCap hremCap hfieldCap s hShell hrem hfield ho hs
  have hO := (B.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
    ho hrem).trans_lt hremCap
  obtain ⟨c₁, cΓ, R, hS⟩ :
      ∃ c₁ cΓ R, D.loc = .sine → j ≠ 0 →
        Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R) := by
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · obtain ⟨c₁, cΓ, R, S⟩ := hShell h.1 h.2
      exact ⟨c₁, cΓ, R, fun _ _ => S⟩
    · exact ⟨0, 0, 0, fun hD hj => (h ⟨hD, hj⟩).elim⟩
  refine hstep κ hκ hκrate j b hb B fieldCap hfieldCap ?_ hfield ho hs
  intro n l x
  obtain ⟨C, hC, hF⟩ := B.exists_ordinaryFieldRows_cutoffMass_le_of_pretrimMass j n l x κ b
    (zero_lt_one.trans_le hb) hfieldCap hfield
  exact (B.centeredFieldLimit_nil_eq_orderedField_of_cutoffMass hValid j l x hS hκ.le
    (zero_lt_one.trans_le hb) hO hC hF ho hs).trans
    (congrFun (congrFun (congrFun (B.orderedField_nil_eq_ordinaryIntegration j) (n + 2)) l) x)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
