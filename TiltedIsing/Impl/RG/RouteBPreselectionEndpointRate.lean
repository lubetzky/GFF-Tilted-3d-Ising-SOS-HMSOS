-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBItem5PreselectionFloor
public import TiltedIsing.Impl.RG.RouteBEndpointRate
public import TiltedIsing.Impl.RG.RouteBOrdinaryEndpointCanonicalRate

/-! # Preselection spatial price and the endpoint rate -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3
open scoped ENNReal

/-- The preselection spatial price fits the endpoint rate when that rate is
used as the endpoint input to the price constructor. -/
theorem packet8RouteBItem5PricesAt_spatial_le_endpointRate
    (sp q i g : P188.Pos) :
    (packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q i g).2.2.val ≤
      (packet8RouteBEndpointRate sp).val := by
  change min (q.val / 96) (min _ (packet8RouteBEndpointRate sp).val) ≤ _
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- A joined ordinary endpoint bound at the canonical rate remains valid at
the spatial price chosen before selection. -/
theorem packet8RouteB_ordinaryEndpoint_le_at_preselectionRate
    (sp q i g : P188.Pos) {p} (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s)
    (hκ : κ ≤ (packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q i g).2.2.val) :
    wickJoinedNormAt K κ b s ≤
      wickJoinedNormAt K (packet8RouteBEndpointRate sp).val b s := by
  unfold wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.tsum_le_tsum
  intro z
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hL : 0 ≤ wickSpatialLength (wickSpatialSites s z.val) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hκ.trans (packet8RouteBItem5PricesAt_spatial_le_endpointRate sp q i g)) hL)) (pow_nonneg hs _)

end TiltedIsing.Impl.RG.Weak51
