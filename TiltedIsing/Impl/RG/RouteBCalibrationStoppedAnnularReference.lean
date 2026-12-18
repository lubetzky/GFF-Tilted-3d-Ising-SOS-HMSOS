-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import all TiltedIsing.Impl.RG.AtomicCovarianceOn

/-! # Moving the reference calibration read to the stopped trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 TiltedIsing.Impl.Reference

/-- A reference read on the compact chart that uses the physical coupling
disc of radius `d` and a signed-read radius `δ` holds on the corresponding
stopped chart after one cold cutoff. Keep the proof of the physical disc
inequality available to select the physical logarithmic orders. -/
theorem packet9RouteB_calibrationReferenceOn_of_compactRead
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) (d δ : ℝ) (hd : 0 < d) (hδ : 0 < δ)
    (Read : ∀ (_ : P.weights.weights ×
      DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b)
      (g : ℝ), |g| < d → Prop)
    (hRead : ∀ i (g : ℝ) (hg : |g| < d), |g| < δ → Read i g hg) :
    Packet8AtomicEventuallyOn P (fun A J =>
      ∃ i : P.weights.weights ×
          DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
        movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2) ∧
        ∃ hg : |J.inverse A.trajectory.quarticLimit| < d,
          Read i (J.inverse A.trajectory.quarticLimit) hg) := by
  have hCold := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic (lt_min hd hδ)
  have hChart := routeBSelected_outer_mem_compact_on_stoppedTrace P
  filter_upwards [hChart, hCold] with β₀ hAt hSmall
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi⟩ := hAt hbase β hβ hb x y hx
  have hg := hSmall hbase β hβ hb x y hx
  dsimp only at hg
  rw [Real.norm_eq_abs] at hg
  exact ⟨i, hi, hg.trans_le (min_le_left ..), hRead i _
    (hg.trans_le (min_le_left ..)) (hg.trans_le (min_le_right ..))⟩

end TiltedIsing.Impl.RG.Weak51
