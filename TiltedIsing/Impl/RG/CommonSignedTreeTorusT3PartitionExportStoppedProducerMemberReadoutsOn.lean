-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerAlignmentOn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerThresholdOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer

/-- Use the member readout at the weight of each pressure-chart point.
Raising the chart's cold threshold keeps its pressure and sector data,
and the stopped producer and alignment use the same run. -/
theorem packet10_stoppedProducers_of_p188MemberReadoutsOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    {support : P188.Pos} (P : P188.Selection F C.weights support)
    (sites : ℕ ≃ HexCoord) {start H : ℝ} (hStart : P.start ≤ start)
    (hShape : C.shape ≤ H) (cutoff : ℝ)
    (hRead : ∀ β (hβ : start ≤ β) (ξ : F.K) (i : C.weights.weights),
      let T := P188.run P β (hStart.trans hβ) ξ i sites
      T.IsMatched ∧ ∃ R : Packet10SectorStoppedNativeReadout T,
        PhysicalT3SourceAt (P.cold β (hStart.trans hβ))
          (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
          (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
          R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size H) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.toPacket10SectorLawChartInputsOn = C.raiseThreshold start ∧
      (∃ A : Packet10StoppedP188AlignmentOn hF D,
        A.support = support ∧ HEq A.selection P ∧ A.selection.s = P.s ∧ A.cutoff = cutoff) ∧
      ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
        D.nativeScale β ξ ≤ coefficientRgMovingScale B q β := by
  let C' := C.raiseThreshold start
  have hCold : start ≤ C'.threshold := le_max_right ..
  have hStart' : P.start ≤ C'.threshold := hStart.trans hCold
  have hMatch β (hβ : C'.threshold ≤ β) ξ i :
      (P188.run P β (hStart'.trans hβ) ξ i sites).IsMatched :=
    (hRead β (hCold.trans hβ) ξ i).1
  have hFinite β (hβ : C'.threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) x y (hx : (x, y) ∈ F.K) :
      let chart := C'.pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        let T := (packet10_stoppedTrajectory_of_p188SelectionOn C' P sites hStart' hMatch
          β hβ hb x y hx v hv).val
        ∃ R : Packet10SectorStoppedNativeReadout T,
          PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) (chart.data.weights v hv)
            (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
            R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size C'.shape := by
    intro chart v hv T
    let ξ : F.K := ⟨(x, y), hx⟩
    let i : C.weights.weights := ⟨chart.data.weights v hv, chart.weights_mem v hv⟩
    obtain ⟨R, hSource⟩ := (hRead β (hCold.trans hβ) ξ i).2
    refine ⟨R, ?_⟩
    intro E U hU hUShape hUSize X hX twist htwist hUnit
    exact hSource E U hU (hUShape.trans hShape) hUSize X hX twist htwist hUnit
  exact ⟨packet10_stoppedProducers_of_p188_and_finiteSourceOn C' P sites hStart' hMatch hFinite, rfl,
    ⟨packet10_stoppedP188Alignment_of_finiteSourceOn hF C' P sites hStart' hMatch hFinite cutoff,
      rfl, HEq.rfl, rfl, rfl⟩,
    packet10_stoppedNativeScale_decay_of_p188_and_finiteSourceOn C' P sites hStart' hMatch hFinite⟩

end TiltedIsing.Impl.RG.Weak51
