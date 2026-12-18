-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVStoppedCouplingDisc

/-! # Stopped coupling in the plane radius -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The stopped common-disc estimate places the normalized coupling in the 
plane-series disc when the Gaussian UV radii are bounded by that disc. -/
theorem packet8_traced_WRadius_of_coldRadius
    {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (c Cuv γseries γvac γW : ℝ)
    (hγseries : 0 < γseries) (hγvac : 0 < γvac)
    (hYBound : Packet8UVYBoundAt A.trajectory.native c γseries Cuv)
    (hVacuum : Packet8UVVacuumZeroFree A.trajectory.native γvac)
    (hColdRadius : C * P.nativeScale β ⟨(x, y), hx⟩ <
      packet8UVDiscriminant A.trajectory.native * min γseries γvac)
    (hMargin : min γseries γvac ≤ γW) :
    ‖((M.coupling / packet8UVDiscriminant A.trajectory.native : ℝ) : ℂ)‖ < γW := by
  have hdisc := packet8_traced_coupling_in_commonUV_disc_of_coldRadius M c Cuv
    γseries γvac hγseries hγvac hYBound hVacuum hColdRadius
  exact hdisc.2.2.2.trans_le hMargin

end TiltedIsing.Impl.RG.Weak51

end
