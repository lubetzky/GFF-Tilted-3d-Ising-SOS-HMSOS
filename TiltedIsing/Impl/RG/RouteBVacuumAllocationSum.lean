-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows

/-! # Signed vacuum contraction with a fixed source allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- At one colour datum and owner assignment, summing the internal
positions and compatible forest histories yields the actual allocated
contraction. The only absolute sum required here is within this fibre. -/
theorem bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord) (r : ℕ)
    (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin e.length → Fin (r+1)) :
    let row (a : BulkVacuumOccurrences d ×
        JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
      bulkVacuumBBFRow g U e ⟨r, d, owner, a.1, a.2⟩
    let K (i : Fin (r+1)) := U (subword e owner i)
    let c := (((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
      ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ))
    Summable (fun a => ‖row a‖) →
    HasSum row (c * sourceRGVacuumContraction g (r+1) d K) := by
  intro row K c hm
  have hh (z : BulkVacuumOccurrences d) :
      (∑ h, row (z,h)) = c * (jetKernelOneStepDatumNormalization d.family *
        sourceRGVacuumForestRow g d K z) :=
    bulkVacuumBBFRow_sum_history g U e r d owner z
  refine hm.of_norm.hasSum_iff.mpr ?_
  rw [hm.of_norm.tsum_prod]
  simp_rw [tsum_fintype, hh]
  rw [tsum_mul_left, tsum_mul_left, sourceRGVacuumContraction_eq_forest]

end TiltedIsing.Impl.RG.Packet3
