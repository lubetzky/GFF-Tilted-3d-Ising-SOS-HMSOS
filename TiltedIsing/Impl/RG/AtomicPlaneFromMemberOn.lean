-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn

/-! # Transport of selected plane limits to the compact atomic consumer -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter TiltedIsing.Impl.Reference
open scoped NNReal Topology

/-- Signed anchored limits on every chart of the selected member transfer to
the exact stopped trajectory and its quartic inverse. -/
theorem packet8_atomicPlane_of_quartic_and_memberAnchoredLimitsOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P)
    (hLimits : ∃ R > (0 : ℝ), ∃ cap > (0 : ℝ),
      ∀ i (g : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R →
        ∀ r, 0 < r → r ≤ cap →
          ∃ μ f, Packet8AtomicAnchored (packet7C3SelectedChart P.hRun.selection.P i) g r μ f) :
    Packet8AtomicRadius (Packet8AtomicPlaneOn P) := by
  obtain ⟨R, hR, cap, hcap, hLimits⟩ := hLimits
  refine ⟨cap, hcap, fun r hr hle => ?_⟩
  have hDisc := packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn P hQuartic
    (Ru := 1) zero_lt_one hR
  have hCut : ∀ᶠ β₀ : ℝ in atTop, P.hRun.cutoff ≤ β₀ := eventually_ge_atTop _
  filter_upwards [hDisc, hCut] with β₀ hDiscAt hCutAt
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse A.trajectory.quarticLimit
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutAt).trans hβ
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
    P.hRun.cutoff hβG hb hx
  have hSame : A.trajectory = Aref.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).symm
  let chart := Q.pressureChart β Aref.stopped hb x y hx
  let w : Q.weights.weights :=
    ⟨chart.data.weights Aref.point.val Aref.point.property, chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run P.hRun.selection β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hNative (d : ℝ) (e : coefficientRgMovingScale P.hRun.selection.B.val P.hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).native = T.native := by
    cases e
    rfl
  have hD : A.trajectory.native = packet7C3SelectedChart P.hRun.selection.P (w, T.parameter) :=
    (congrArg Packet8NativeTrajectoryAt.native (hSame.trans hRun')).trans (hNative _ hd)
  have hg : (g : ℂ) ∈ Metric.ball (0 : ℂ) R := (hDiscAt hbase β hβ hb x y hx).2
  change ∃ μ f, Packet8AtomicAnchored A.trajectory.native g r μ f
  rw [hD]
  exact hLimits (w, T.parameter) g hg r hr hle

end TiltedIsing.Impl.RG.Weak51
