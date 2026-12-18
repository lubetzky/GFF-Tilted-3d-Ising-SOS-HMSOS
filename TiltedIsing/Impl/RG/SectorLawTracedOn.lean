-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawFromScopedProducersOn
public import TiltedIsing.Impl.RG.CriticalFlowSelectedSourceOn

/-! # Provenance of the stopped sector law -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Topology Transfer

/-- The chart point and native source selected together. -/
structure Packet10SectorLawTraceAtOn {F : Family} (P : Packet10SectorLawStoppedProducerInputsOn F)
    {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) where
  stopped : P.threshold ≤ β
  point : (P.pressureChart β stopped hb x y hx).domain
  trajectory : Packet8NativeTrajectoryAt hb hx
    ((P.pressureChart β stopped hb x y hx).data.weights point.val point.property)
    (P.nativeScale β ⟨(x, y), hx⟩)
  density : ∀ i, lozengeOrientationDensity
    ((P.pressureChart β stopped hb x y hx).data.law point.val point.property) i =
      coefficientRgDensity x y i
  mixing : HmsosMixingLozengeLaw
    ((P.pressureChart β stopped hb x y hx).data.law point.val point.property)
  localLimit : CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
    (coefficientRgSlopeMemSlice F.range hx β)
    ((P.pressureChart β stopped hb x y hx).data.law point.val point.property)
  matched : Packet8NativeSelectedMemberAt
    ((P.pressureChart β stopped hb x y hx).data.law point.val point.property) trajectory
  logMgf : ∀ E, Complex.log ∘ hmsosPlaneSourceMgf
    ((P.pressureChart β stopped hb x y hx).data.law point.val point.property).measure E
      =ᶠ[𝓝 0] trajectory.sourceLimit (E := E)
  fourth : ∀ e : Fin 4 → CoefficientRgEdge,
    (coefficientRgEdgeCumulant
      ((P.pressureChart β stopped hb x y hx).data.law point.val point.property) 4 e : ℂ) =
      24 * coefficientRgSourceTupleReadout (fun E => trajectory.sourceLimit (E := E)) e

/-- Recover the full scoped-selection witness above the raised cold threshold. -/
@[expose] noncomputable def packet10_sectorLawSelection_traced_provenanceOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ)
    {β x y : ℝ}
    (hβ : max (packet10_sectorLawSelection_of_stoppedProducersOn F hF P).threshold β₀ ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    Packet10SectorLawTraceAtOn P hb hx := by
  let hselect := eventually_atTop.mp
    (physicalPacketFive_selectedLaw_of_scopedLawOn_and_t3 F hF P.weights P.scopedLaw P.shape P.shape_le)
  have hold : max P.threshold hselect.choose ≤ β := (le_max_left ..).trans hβ
  have hP : P.threshold ≤ β := (le_max_left ..).trans hold
  let chart := P.pressureChart β hP hb x y hx
  have hsupply : Nonempty (Packet10SectorLawTraceAtOn P hb hx) := by
    obtain ⟨b, hbPos, hsector⟩ := P.sectorSource β hP hb x y hx
    have hnative : ∀ v (hv : v ∈ chart.domain),
        ∃ T : Packet8NativeTrajectoryAt hb hx (chart.data.weights v hv)
          (P.nativeScale β ⟨(x, y), hx⟩),
          T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T P.shape) := by
      intro v hv
      let T := P.trajectory β hP hb x y hx v hv
      let R := P.nativeReadout β hP hb x y hx v hv
      exact ⟨T.val, T.property,
        ⟨⟨R.vacuum, R.response, R.radius, R.radius_pos, R.error, R.size,
          R.normalizationConstant, R.ultraviolet_eq, R.scaleTerm_eq, R.denominator,
          P.physicalT3Source β hP hb x y hx v hv⟩⟩⟩
    obtain ⟨v, hv, T, hd, hm, hl, hmatched, hgerm, hfourth⟩ :=
      hselect.choose_spec β ((le_max_right ..).trans hold) hb x y hx chart.domain chart.floor
        chart.data chart.compact chart.weights_mem _ b hbPos hsector hnative
    exact ⟨⟨hP, ⟨v, hv⟩, T, hd, hm, hl, hmatched, hgerm, hfourth⟩⟩
  exact Classical.choice hsupply

/-- Select the chart law carried by the retained witness. -/
@[expose] noncomputable def packet10_sectorLawSelection_tracedOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ) :
    Packet10SectorLawSelection F where
  threshold := max (packet10_sectorLawSelection_of_stoppedProducersOn F hF P).threshold β₀
  threshold_pos := (packet10_sectorLawSelection_of_stoppedProducersOn F hF P).threshold_pos.trans_le
    (le_max_left ..)
  select β hβ hb x y hx :=
    let A := packet10_sectorLawSelection_traced_provenanceOn F hF P β₀ hβ hb hx
    ⟨(P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property,
      A.localLimit, A.mixing⟩

/-- The selected law has the matched trajectory and log-MGF germ from its trace. -/
theorem packet10_sectorLawSelection_traced_matchedOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ)
    {β x y : ℝ} (hβ : (packet10_sectorLawSelection_tracedOn F hF P β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    let A := packet10_sectorLawSelection_traced_provenanceOn F hF P β₀ hβ hb hx
    let ν := ((packet10_sectorLawSelection_tracedOn F hF P β₀).select β hβ hb x y hx).val
    Packet8NativeSelectedMemberAt ν A.trajectory ∧
      ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E
        =ᶠ[𝓝 0] A.trajectory.sourceLimit (E := E) := by
  let A := packet10_sectorLawSelection_traced_provenanceOn F hF P β₀ hβ hb hx
  exact ⟨A.matched, A.logMgf⟩

end TiltedIsing.Impl.RG.Weak51
