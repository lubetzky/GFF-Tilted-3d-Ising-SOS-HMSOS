-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JointLawFromProducers
public import TiltedIsing.Impl.RG.CriticalFlowScopedSelection

/-! # Sector-law selection from scoped producers -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer

/-- The compact pressure chart used by the scoped at a slope and temperature. -/
structure Packet10SectorPressureChartAt {F : Family} (W : CoefficientRgCompactLiquidWeightSet)
    {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) where
  domain : Set (ℝ × ℝ)
  floor : ℕ
  data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb
    (coefficientRgSlopeMemSlice F.range hx β) domain floor
  compact : IsCompact domain
  weights_mem : ∀ v (hv : v ∈ domain), data.weights v hv ∈ W.weights

/-- The scoped law, compact charts and winding-sequence sources used by both
forms of the comparison producer. -/
structure Packet10SectorLawChartInputs (F : Family) where
  weights : CoefficientRgCompactLiquidWeightSet
  shape : ℝ
  shape_le : F.D.shapeConstant ≤ shape
  scopedLaw : CoefficientRgCanonicalLawAtRateScoped F.D (1 / 2)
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
structure Packet10SectorLawProducerInputs (F : Family) extends Packet10SectorLawChartInputs F where
  nativeSource : ∀ (β : ℝ) (hβ : threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := pressureChart β hβ hb x y hx
      ∃ d : ℝ, ∀ v (hv : v ∈ chart.domain),
        ∃ T : Packet8NativeTrajectoryAt hb hx (chart.data.weights v hv) d,
          T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T shape)

/-- The data and denominator comparison for the matched member, with the T3
estimate supplied separately on the same dispersion, vacuum, disc and floor. -/
structure Packet10SectorStoppedNativeReadout {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) where
  vacuum : ℂ
  response : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E
  radius : Finset CoefficientRgEdge → ℝ
  radius_pos : ∀ E, 0 < radius E
  error : Finset CoefficientRgEdge → ℝ
  size : Finset CoefficientRgEdge → ℕ
  normalizationConstant : {c : ℝ // 0 < c}
  ultraviolet_eq : ∀ E, (response E).ultraviolet = T.uvSource (E := E)
  scaleTerm_eq : ∀ E j, (response E).scaleTerm j = T.shellSource (E := E) j
  denominator : ∀ (U : RGTorusShape) (hU : U ∈ (F.D.slice β).tori),
    size ∅ ≤ (U.scale : ℕ) →
    normalizationConstant.val * hmsosCanonicalSourceNormalization U
      (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)) vacuum ≤
      ∑' M : RGTorusPerfectEdgeMatching U,
        interactingWitnessCanonicalWeight ((F.D.slice β).torusCoefficient β (x, y) U hU) w M

/-- The chartwise stopped-source premises. The finite-source estimate is the
output of the selected-stop producer with its response limit unchanged. -/
structure Packet10SectorLawStoppedProducerInputs (F : Family)
    extends Packet10SectorLawChartInputs F where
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
@[expose] noncomputable def packet10_sectorLawSelection_of_scopedProducers
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawProducerInputs F) :
    Packet10SectorLawSelection F := by
  let hselect := eventually_atTop.mp
    (selectionViaOriginal_of_scopedLaw F hF P.weights P.scopedLaw P.shape P.shape_le)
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
@[expose] noncomputable def packet10_sectorLawSelection_of_stoppedProducers
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputs F) :
    Packet10SectorLawSelection F :=
  packet10_sectorLawSelection_of_scopedProducers F hF
    { toPacket10SectorLawChartInputs := P.toPacket10SectorLawChartInputs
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
