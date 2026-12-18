-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Common exhaustion of the original-position UV correction rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- Take the original input window and retained jet section to infinity
on the same product filter. Each individual correction history is
tested on the original labelled word through both exhaustions. -/
theorem physicalT3_nativeUV_correctionScalar_tendsto_of_outerEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : Finset HexVertex → SourceWord → Raw) (U B : SourceWord → Raw)
    (hK : ∀ W w n a x, ‖K W w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hLim : ∀ w n a x, Tendsto (fun W => K W w n a x) atTop (𝓝 (U w n a x)))
    (e : SourceWord) (he : e ≠ [])
    (hMass : Summable (fun i => ‖bulkVacuumBBFRow g B e i‖)) :
    let L : Filter (Finset HexVertex × Finset Pt) := atTop ×ˢ atTop
    Tendsto (fun W => ∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict W.2 (K W.1)) e i)
      L (𝓝 (connectedScalar g U e)) := by
  intro L
  let R (W : Finset HexVertex × Finset Pt) := vacuumPlanarSpatialRestrict W.2 (K W.1)
  have hR (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun W => R W w n a x) L (𝓝 (U w n a x)) := by
    apply ((hLim w n a x).comp (tendsto_fst (f := atTop) (g := atTop))).congr'
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (Finset.univ.image x))] with W hW
    exact (if_pos (fun i => hW (Finset.mem_image_of_mem x (Finset.mem_univ i)))).symm
  have hDom (W : Finset HexVertex × Finset Pt) (w : SourceWord)
      (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) : ‖R W w n a x‖ ≤ ‖B w n a x‖ := by
    unfold R vacuumPlanarSpatialRestrict
    split
    · exact hK _ _ _ _ _
    · simpa only [norm_zero] using norm_nonneg (B w n a x)
  have hAbs : Summable (fun i => ‖bulkVacuumBBFRow g U e i‖) :=
    hMass.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      bulkVacuumBBFRow_norm_le_of_coefficients g U B e i hU)
  rw [← (bulkVacuumBBFRows_hasSum_of_summable g U he hAbs).tsum_eq]
  exact tendsto_tsum_of_dominated_convergence hMass
    (fun i => bulkVacuumBBFRow_tendsto_of_coefficients g R U e i hR)
    (Eventually.of_forall fun W i => bulkVacuumBBFRow_norm_le_of_coefficients g (R W) B e i (hDom W))

end TiltedIsing.Impl.RG.Packet3
