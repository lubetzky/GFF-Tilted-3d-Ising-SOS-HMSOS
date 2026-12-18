-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.TracedQuarticInverseBound
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.TracedFourSourceDisc

/-! # Common-disc containment for the stopped quartic inverse -/

public section

open Filter TiltedIsing.Impl.Reference
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Every stopped reference selected above a common cutoff evaluates its
quartic inverse in both family discs. The radii precede the stopped chart. -/
theorem packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) {Ru : ℝ≥0} {Rv : ℝ} (hRu : 0 < Ru) (hRv : 0 < Rv) :
    Packet8AtomicEventuallyOn P fun A J =>
      let g := J.inverse A.trajectory.quarticLimit
      ‖(g : ℂ)‖₊ < Ru ∧ (g : ℂ) ∈ Metric.ball (0 : ℂ) Rv := by
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let R := packet8_stoppedReference_of_packet5On P
  obtain ⟨βref, hReference, _⟩ := P.reference_estimates
  obtain ⟨C, σ, hC, hσ, hInv⟩ := packet8_quartic_preimage_le_of_selectedCoupling hReference
  obtain ⟨L, hL⟩ := hQuartic
  obtain ⟨βquartic, hAt⟩ := along_stopped P.hRun hL
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hDecay := firstBulkRate_tendsto_zero B q hq
  have hCold (D ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β : ℝ in atTop, D * coefficientRgMovingScale B q β < ε :=
    (tendsto_order.1 (by simpa only [coefficientRgMovingScale, mul_zero] using hDecay.const_mul D)).2 ε hε
  obtain ⟨βcold, hColdAt⟩ := eventually_atTop.mp
    (hScale.and ((hCold L.val (min σ R.σ) (lt_min hσ R.inverse_radius_pos)).and
      (hCold (C * L.val) (min (Ru : ℝ) Rv) (lt_min (NNReal.coe_pos.mpr hRu) hRv))))
  refine eventually_atTop.mpr ⟨max βref (max βquartic βcold), ?_⟩
  intro β₀ h₀ hbase β hβ hb x y hx
  have href : βref ≤ β₀ := (le_max_left ..).trans h₀
  have hquartic : βquartic ≤ β₀ := ((le_max_left ..).trans (le_max_right ..)).trans h₀
  have hcold : βcold ≤ β := (((le_max_right ..).trans (le_max_right ..)).trans h₀).trans
    ((le_max_right ..).trans hβ)
  have hβref : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q βref).threshold ≤ β :=
    (max_le_max le_rfl href).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q βref hβref hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  have hSame : Aref.trajectory = A.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q βref hβref hb hx).symm.trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx)
  obtain ⟨hScaleAt, hQuarticSmall, hCouplingSmall⟩ := hColdAt β hcold
  have hEll : |A.trajectory.quarticLimit| ≤ L.val * coefficientRgMovingScale B q β :=
    (hAt β₀ hquartic β hβ hb x y hx).trans
      (mul_le_mul_of_nonneg_left (hScaleAt ⟨(x, y), hx⟩) L.property.le)
  have hEllSmall := hEll.trans_lt hQuarticSmall
  obtain ⟨hg, hValue⟩ := J.inverse_spec _ (hEllSmall.trans_le (min_le_right _ _))
  have hBound : |J.inverse A.trajectory.quarticLimit| ≤ C * |A.trajectory.quarticLimit| :=
    hInv (⟨⟨β, hβref, hb⟩, ⟨(x, y), hx⟩⟩)
      (hEllSmall.trans_le (min_le_left _ _)) hg hValue J.forward_injective
      (fun u hu => by rw [show Aref.trajectory.native = A.trajectory.native from
        congrArg Packet8NativeTrajectoryAt.native hSame]; exact J.quartic_forward u hu)
  have hTotal := hBound.trans (mul_le_mul_of_nonneg_left hEll hC.le)
  rw [← mul_assoc] at hTotal
  exact packet8_coupling_mem_uv_and_receiving_discs_of_cold hTotal hCouplingSmall

end TiltedIsing.Impl.RG.Weak51
