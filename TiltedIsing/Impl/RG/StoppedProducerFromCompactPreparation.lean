-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedCompactAlignedS8
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerThresholdOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- Install the trajectory and finite-source readout certified at the
compact prepared point for each pressure-chart weight. -/
@[expose] noncomputable def packet10_stoppedProducersOn_of_compactPreparedReadouts
    {F : Family} (C : Packet10SectorLawChartInputsOn F)
    {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (P : PacketFiveCanonicalPreparedCompactSelection windowsFilter F C.weights H εP Buv rate Nseed)
    (hShape : C.shape ≤ H) (d : ℝ → ℝ)
    (hRead : ∀ β hβ hb ξ w, (P.selected β hβ hb ξ w).HasStoppedReadout (ξ := ξ) (d β)) :
    Packet10SectorLawStoppedProducerInputsOn F := by
  let C' := C.raiseThreshold P.cold.val
  have hCold : P.cold.val ≤ C'.threshold := le_max_right ..
  have hAt (β : ℝ) (hβ : C'.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
      (x y : ℝ) (hx : (x, y) ∈ F.K) :
      let chart := C'.pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        let ξ : F.K := ⟨(x, y), hx⟩
        let w : C.weights.weights := ⟨chart.data.weights v hv, chart.weights_mem v hv⟩
        let A := P.selected β (hCold.trans hβ) hb ξ w
        ∃ (hd : A.d = d β) (T : Packet8NativeTrajectoryAt hb hx w.val (d β)),
          (hd ▸ A.member) = T.toActiveCarrier (ξ := ξ) ∧ T.IsMatched ∧
          ∃ R : Packet10SectorStoppedNativeReadout T,
            A.vacuum = R.vacuum ∧ R.size ∅ = P.size β (hCold.trans hβ) hb ∧
            PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) w.val
              (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
              R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size C'.shape := by
    intro chart v hv ξ w A
    obtain ⟨hd, T, hMember, hMatch, R, hVacuum, hSize, hSource⟩ :=
      hRead β (hCold.trans hβ) hb ξ w
    refine ⟨hd, T, hMember, hMatch, R, hVacuum, hSize, ?_⟩
    intro E U hU hUShape hUSize X hX twist hTwist hUnit
    exact hSource E U hU (hUShape.trans hShape) hUSize X hX twist hTwist hUnit
  let point β hβ hb x y hx v hv := (hAt β hβ hb x y hx v hv).choose_spec
  let readout β hβ hb x y hx v hv := (point β hβ hb x y hx v hv).choose_spec.2.2
  exact {
    toPacket10SectorLawChartInputsOn := C'
    nativeScale := fun β _ => d β
    trajectory := fun β hβ hb x y hx v hv =>
      ⟨(point β hβ hb x y hx v hv).choose, (point β hβ hb x y hx v hv).choose_spec.2.1⟩
    nativeReadout := fun β hβ hb x y hx v hv => (readout β hβ hb x y hx v hv).choose
    physicalT3Source :=
      fun β hβ hb x y hx v hv => (readout β hβ hb x y hx v hv).choose_spec.2.2
  }

/-- Project the compact producer into the full-range interface when the
caller supplies the full-range law. -/
@[expose] def Packet10SectorLawStoppedProducerInputsOn.toFullRange_of_scopedLaw
    {F : Family} (D : Packet10SectorLawStoppedProducerInputsOn F)
    (hLaw : CoefficientRgCanonicalLawAtRateScoped F.D (1 / 2)) :
    Packet10SectorLawStoppedProducerInputs F where
  toPacket10SectorLawChartInputs :=
    ⟨D.weights, D.shape, D.shape_le, hLaw, D.threshold, D.threshold_pos,
      D.pressureChart, D.sectorSource⟩
  nativeScale := D.nativeScale
  trajectory := D.trajectory
  nativeReadout := D.nativeReadout
  physicalT3Source := D.physicalT3Source

end TiltedIsing.Impl.RG.Weak51
