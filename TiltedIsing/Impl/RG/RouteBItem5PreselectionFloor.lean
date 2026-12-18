-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBItem5NamedDegree
public import TiltedIsing.Impl.RG.RouteBReferenceCurvatureShells

/-! # Route B prices fixed before the selected member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 TiltedIsing.Impl.Reference

/-- Curvature and causal prices used to choose the Item 5 degree. -/
@[expose] noncomputable def packet8RouteBItem5PricesAt
    (sp u q i g : P188.Pos) : P188.Pos × P188.Pos × P188.Pos :=
  let h := routeB_curvatureShells_on_compactNativeCharts sp.val sp.property
  let r := h.choose_spec.choose_spec
  let l := r.choose_spec
  let m := l.choose_spec
  let t := m.choose_spec
  let p := t.choose_spec
  (⟨2 * max i.val l.choose, mul_pos two_pos (i.property.trans_le (le_max_left ..))⟩,
   ⟨2 * max g.val (max m.choose t.choose),
     mul_pos two_pos (g.property.trans_le (le_max_left ..))⟩,
   ⟨min (q.val / 96) (min r.choose u.val),
     lt_min (div_pos q.property (by norm_num)) (lt_min p.2.2.1 u.property)⟩)

/-- The Item 5 degree at the preselection prices. -/
@[expose] noncomputable def packet8RouteBItem5FloorAt
    (sp u q i g : P188.Pos) : ℝ :=
  let p := packet8RouteBItem5PricesAt sp u q i g
  packet8RouteBItem5Degree p.1.property p.2.1.property p.2.2.property
    one_pos one_pos zero_le_one one_pos (show 0 ≤ 16 * sp.val by positivity [sp.property])

end TiltedIsing.Impl.RG.Weak51
