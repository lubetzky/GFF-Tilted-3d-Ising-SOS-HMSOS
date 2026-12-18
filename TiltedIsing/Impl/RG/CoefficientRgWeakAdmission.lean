-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement

/-! # Admission facts for the general coefficient-RG statement -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

/-- A constant slice keeps one fixed bounded torus collection. -/
theorem fixedCollection_constant (D : RGAdmissible (ℝ × ℝ)) :
    FixedCollection (TemperatureIndexedFamily.constant D) :=
  ⟨D.tori, D.shapeConstant, D.bounded_shape,
    Eventually.of_forall fun _ => ⟨0,fun _ _ => Iff.rfl⟩⟩

/-- Each positive slope gives a compact singleton slope range. -/
theorem compactPositiveSlopes_singleton (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : CompactPositiveSlopes ({(x,y)} : Set (ℝ × ℝ)) := by
  exact ⟨isCompact_singleton,fun _ h => (Set.mem_singleton_iff.mp h) ▸ ⟨hx,hy⟩⟩

end
end TiltedIsing.Impl.RG.Weak51
end
