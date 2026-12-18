-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JointLawFromProducers
public import TiltedIsing.Impl.RG.SectorLawFromScopedProducers
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CriticalFlowSelectedSourceOn

/-! # Sector-law selection from scoped producers -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer

/-- The scoped law, compact charts and winding-sequence sources used by both
forms of the comparison producer. -/
structure Packet10SectorLawChartInputsOn (F : Family) where
  weights : CoefficientRgCompactLiquidWeightSet
  shape : ℝ
  shape_le : F.D.shapeConstant ≤ shape
  scopedLaw : CoefficientRgCanonicalLawAtRateScopedOn F.D F.K F.range (1 / 2)
  threshold : ℝ
  threshold_pos : 0 < threshold
  pressureChart : ∀ (β : ℝ), threshold ≤ β →
    ∀ (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      Packet10SectorPressureChartAt weights hb hx
  sectorSource : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      ∃ b : ℝ, 0 < b ∧
        PhysicalPacketFiveSectorSourceInputs (pressureChart β hβ hb x y hx).data shape b

/-- The four inputs to the scoped. The two source producers
use the pressure chart chosen by the chart producer. -/
structure Packet10SectorLawProducerInputsOn (F : Family) extends Packet10SectorLawChartInputsOn F where
  nativeSource : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := pressureChart β hβ hb x y hx
      ∃ d : ℝ, ∀ v (hv : v ∈ chart.domain),
        ∃ T : Packet8NativeTrajectoryAt hb hx (chart.data.weights v hv) d,
          T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T shape)

/-- The chartwise stopped-source premises. The finite-source estimate is the
output of the selected-stop producer with its response limit unchanged. -/
structure Packet10SectorLawStoppedProducerInputsOn (F : Family)
    extends Packet10SectorLawChartInputsOn F where
  nativeScale : ℝ → F.K → ℝ
  trajectory : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        { T : Packet8NativeTrajectoryAt hb hx (chart.data.weights v hv) (nativeScale β ⟨(x, y), hx⟩) //
          T.IsMatched }
  nativeReadout : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        Packet10SectorStoppedNativeReadout (trajectory β hβ hb x y hx v hv).val
  physicalT3Source : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        let T := (trajectory β hβ hb x y hx v hv).val
        let R := nativeReadout β hβ hb x y hx v hv
        PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) (chart.data.weights v hv)
          (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
          R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size shape

/-- Choose the prescribed-sector law from the scoped selector for use by both
the covariance and cumulant producers. -/
@[expose] noncomputable def packet10_sectorLawSelection_of_scopedProducersOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawProducerInputsOn F) :
    Packet10SectorLawSelection F := by
  let hselect := eventually_atTop.mp
    (physicalPacketFive_selectedLaw_of_scopedLawOn_and_t3 F hF P.weights P.scopedLaw P.shape P.shape_le)
  refine ⟨max P.threshold hselect.choose, P.threshold_pos.trans_le (le_max_left ..), ?_⟩
  intro β hβ hb x y hx
  have hP : P.threshold ≤ β := (le_max_left ..).trans hβ
  let chart := P.pressureChart β hP hb x y hx
  have hlaw : ∃ ν : StationaryErgodicLozengeLaw,
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) ν ∧ HmsosMixingLozengeLaw ν := by
    obtain ⟨b, hbPos, hsector⟩ := P.sectorSource β hP hb x y hx
    obtain ⟨d, hnative⟩ := P.nativeSource β hP hb x y hx
    obtain ⟨v, hv, T, _, hmix, hlimit, _⟩ :=
      hselect.choose_spec β ((le_max_right ..).trans hβ) hb x y hx chart.domain chart.floor
        chart.data chart.compact chart.weights_mem d b hbPos hsector hnative
    exact ⟨chart.data.law v hv, hlimit, hmix⟩
  exact ⟨hlaw.choose, hlaw.choose_spec⟩

/-- Assemble the native comparison from the matched readout and the T3
estimate, then choose one law. -/
@[expose] noncomputable def packet10_sectorLawSelection_of_stoppedProducersOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) :
    Packet10SectorLawSelection F :=
  packet10_sectorLawSelection_of_scopedProducersOn F hF
    { toPacket10SectorLawChartInputsOn := P.toPacket10SectorLawChartInputsOn
      nativeSource := by
        intro β hβ hb x y hx
        refine ⟨P.nativeScale β ⟨(x, y), hx⟩, fun v hv => ?_⟩
        let T := P.trajectory β hβ hb x y hx v hv
        let R := P.nativeReadout β hβ hb x y hx v hv
        exact ⟨T.val, T.property,
          ⟨⟨R.vacuum, R.response, R.radius, R.radius_pos, R.error, R.size,
            R.normalizationConstant, R.ultraviolet_eq, R.scaleTerm_eq, R.denominator,
            P.physicalT3Source β hβ hb x y hx v hv⟩⟩⟩ }

end TiltedIsing.Impl.RG.Weak51
