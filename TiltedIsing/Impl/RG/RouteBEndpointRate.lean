-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry
public import TiltedIsing.Impl.RG.RouteBReferenceOrderedEndpointSum
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryJoinedMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactBudgets
public import TiltedIsing.Impl.Reference.C3QuarticPhaseFreeSeedBound
import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeCutoff

/-! # A support-uniform endpoint rate for the route B prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 TiltedIsing.Impl.Reference

/-- A positive rate fixed by the support bound and the uniform UV estimates. -/
@[expose] noncomputable def packet8RouteBEndpointRate (sp : P188.Pos) : P188.Pos :=
  let a := nativeUVC3TorusShellEdgeMass_le 1 one_pos
  let b := nativeUVC3TopShellEdgeMass_le false
  let c := nativeUVC3TopShellEdgeMass_le true
  let d := nativeUVC3TopBubbleDifference_weightedMoment_le false
  let e := nativeUVC3TopBubbleDifference_weightedMoment_le true
  let η := min a.choose (min (min b.choose c.choose) (min d.choose e.choose)) / 2
  have hη : 0 < η := half_pos (lt_min a.choose_spec.choose_spec.1
    (lt_min (lt_min b.choose_spec.choose_spec.1 c.choose_spec.choose_spec.1)
      (lt_min d.choose_spec.choose_spec.1 e.choose_spec.choose_spec.1)))
  let f := (@packet7C3PhaseFree_endpointMark_normAt_le_of_variation
    coefficientRgReferenceSampler).choose_spec
  let g := f.choose_spec.choose_spec
  let j := (@routeB_ordinaryTrim_joinedNormAt_le_variation coefficientRgReferenceSampler).choose_spec
  let r := jetCircularSampling_row_bound.choose_spec
  let T := max 1 (4 * sp.val)
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  ⟨min f.choose (min g.choose (min j.choose (min r.choose (η / Real.sqrt T)))) / 24,
    div_pos (lt_min g.choose_spec.2.1 (lt_min g.choose_spec.2.2.2.1
      (lt_min j.choose_spec.2.1 (lt_min r.choose_spec.2.1
        (div_pos hη (Real.sqrt_pos.mpr ht)))))) (by norm_num)⟩

end TiltedIsing.Impl.RG.Weak51
