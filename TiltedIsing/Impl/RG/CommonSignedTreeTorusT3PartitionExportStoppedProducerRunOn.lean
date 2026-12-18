-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawFromScopedProducersOn
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge

/-- Use one selection and one site enumeration throughout the pressure
chart. Both the cold scale and the trajectory are read from that selection. -/
@[expose] def packet10_stoppedTrajectory_of_p188SelectionOn
    {F : Family} (C : Packet10SectorLawChartInputsOn F) {support : P188.Pos}
    (S : P188.Selection F C.weights support) (sites : ℕ ≃ HexCoord)
    (hStart : S.start ≤ C.threshold)
    (hMatch : ∀ β (hβ : C.threshold ≤ β) (ξ : F.K) (i : C.weights.weights),
      (P188.run S β (hStart.trans hβ) ξ i sites).IsMatched)
    (β : ℝ) (hβ : C.threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K) :
    let chart := C.pressureChart β hβ hb x y hx
    ∀ v (hv : v ∈ chart.domain),
      {T : Packet8NativeTrajectoryAt hb hx (chart.data.weights v hv)
          (coefficientRgMovingScale S.B.val S.q.val β) // T.IsMatched} := by
  intro chart v hv
  let i : C.weights.weights := ⟨chart.data.weights v hv, chart.weights_mem v hv⟩
  exact ⟨P188.run S β (hStart.trans hβ) ⟨(x, y), hx⟩ i sites,
    hMatch β hβ ⟨(x, y), hx⟩ i⟩

end TiltedIsing.Impl.RG.Weak51
