-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrderTaylor

/-! # The original canonical correction data at finite complete degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The finite colour index enumerates each original canonical datum
with the specified complete input cutoff exactly once. -/
@[expose] noncomputable def vacuumPlanarSpatial_boundedColorEquiv (r cut : ℕ) :
    VacuumPlanarSpatialBoundedColorIndex r cut ≃
      {d : JetKernelOneStepColorDatum (r+1) // ∀ i, d.degree i+2 ≤ 2*cut} :=
  let H (f : Fin (r+1) → ℕ) :=
    Σ e : ↥(jetKernelOneStepRetainedBox f),
      Σ S : JetKernelOneStepSelections (fun i => f i+2) e.val,
        JetKernelOneStepColorFiber f e.val S
  let p (f : Fin (r+1) → ℕ) := ∀ i, Even (f i+2) ∧ f i+2 ≤ 2*cut
  let E : (Fin (r+1) → Fin cut) ≃ {f // p f} :=
    (Equiv.piCongrRight fun _ => hmsosSampledShell_completeDegreeEquiv cut).trans
      Equiv.subtypePiEquivPi.symm
  let M : VacuumPlanarSpatialBoundedColorIndex r cut ≃ (Σ f : {f // p f}, H f.val) :=
    Equiv.sigmaCongr E fun _ => Equiv.refl _
  let D : {d : JetKernelOneStepColorDatum (r+1) // ∀ i, d.degree i+2 ≤ 2*cut} ≃
      {x : Σ f, H f // p x.1} :=
    (jetKernelOneStepCanonicalEquiv (Nat.succ_pos r)).subtypeEquiv (fun d => by
      constructor
      · exact fun h i => ⟨d.even i, h i⟩
      · exact fun h i => (h i).2)
  M.trans ((Equiv.subtypeSigmaEquiv H p).symm.trans D.symm)

/-- Reindexing changes only the index carrier. -/
theorem vacuumPlanarSpatial_boundedColorEquiv_apply {r cut : ℕ}
    (i : VacuumPlanarSpatialBoundedColorIndex r cut) :
    (vacuumPlanarSpatial_boundedColorEquiv r cut i).val =
      vacuumPlanarSpatial_boundedColorDatum i := rfl

end TiltedIsing.Impl.RG.Packet3

