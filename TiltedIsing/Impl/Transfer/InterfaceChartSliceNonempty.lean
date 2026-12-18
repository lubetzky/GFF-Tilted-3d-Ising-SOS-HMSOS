-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicRetainedTests

/-! # Nonempty planar incidence tiles -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Every labelled planar incidence contains a tile, before taking the quotient. -/
theorem planarHistory_componentSliceTiles_nonempty
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    {C : h.overlapGraph.ConnectedComponent} (p : SosPlanarComponentSlice h C) :
    (planarHistory_componentSliceTiles h hS p).Nonempty := by
  cases p with
  | inl p =>
    obtain ⟨q, hq⟩ := p.2
    refine ⟨SosLocalPlanarHistory.faceTile q, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact (h.sliceFaces_finite hS _ _ _).mem_toFinset.mpr hq
  | inr p =>
    obtain ⟨q, hq⟩ := p.2
    refine ⟨SosLocalPlanarHistory.faceTile q, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact (h.sliceFaces_finite hS _ _ _).mem_toFinset.mpr hq

end
end TiltedIsing.Impl.Transfer
