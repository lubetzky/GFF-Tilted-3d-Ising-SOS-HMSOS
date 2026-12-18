-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerRunOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Packet3 Transfer

/-- Install a finite-source comparison and its readout together on the run
from a fixed selection. The source proof shares the selected
response, vacuum and radius with the denominator. -/
@[expose] noncomputable def packet10_stoppedProducers_of_p188_and_finiteSourceOn
    {F : Family} (C : Packet10SectorLawChartInputsOn F) {support : P188.Pos}
    (S : P188.Selection F C.weights support) (sites : ℕ ≃ HexCoord)
    (hStart : S.start ≤ C.threshold)
    (hMatch : ∀ β (hβ : C.threshold ≤ β) (ξ : F.K) (i : C.weights.weights),
      (P188.run S β (hStart.trans hβ) ξ i sites).IsMatched)
    (hFiniteSource : ∀ (β : ℝ) (hβ : C.threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let chart := C.pressureChart β hβ hb x y hx
      ∀ v (hv : v ∈ chart.domain),
        let T := (packet10_stoppedTrajectory_of_p188SelectionOn C S sites hStart hMatch
          β hβ hb x y hx v hv).val
        ∃ R : Packet10SectorStoppedNativeReadout T,
          PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) (chart.data.weights v hv)
            (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
            R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size C.shape) :
    Packet10SectorLawStoppedProducerInputsOn F where
  toPacket10SectorLawChartInputsOn := C
  nativeScale β _ := coefficientRgMovingScale S.B.val S.q.val β
  trajectory := packet10_stoppedTrajectory_of_p188SelectionOn C S sites hStart hMatch
  nativeReadout β hβ hb x y hx v hv := (hFiniteSource β hβ hb x y hx v hv).choose
  physicalT3Source β hβ hb x y hx v hv := (hFiniteSource β hβ hb x y hx v hv).choose_spec

end TiltedIsing.Impl.RG.Weak51
