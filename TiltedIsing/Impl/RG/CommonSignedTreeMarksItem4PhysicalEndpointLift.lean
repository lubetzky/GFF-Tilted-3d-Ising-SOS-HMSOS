-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Coordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass
import Mathlib.Tactic

/-! # The full physical endpoint in the joint Banach coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Encode a full joined-norm endpoint in the actual kernel coordinate,
leaving all scalar coordinates zero. This applies after a fixed ultraviolet
correction, where the endpoint can already contain nonzero jet labels. -/
theorem Item4EndpointCoordinates.exists_endpoint_of_joinedMass
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (J : ℕ)
    (V : JetKernel p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : wickJoinedNormAt V Q.κ Q.ρ Q.s ≤ ENNReal.ofReal δ) :
    ∃ x : Item4EndpointCoordinates p Q J, x.endpoint = V ∧ x.2 = 0 ∧ ‖x‖ ≤ δ
    := by
  have hFin : (wickJoinedReweight V Q.κ Q.s).FiniteAt Q.κ Q.ρ Q.s := by
    rw [JetKernel.FiniteAt, wickJoinedReweight_normAt _ _ _ _ Q.scale_pos.le]
    exact hV.trans_lt ENNReal.ofReal_lt_top
  let U : JetKernelFiniteInputSpace p Q := ⟨wickJoinedReweight V Q.κ Q.s, hFin⟩
  let x : Item4EndpointCoordinates p Q J := (U, 0)
  have hEq : x.endpoint = V := by
    change wickJoinedReweight (wickJoinedReweight V Q.κ Q.s) (-Q.κ) Q.s = V
    simpa only [neg_neg] using item4_joinedReweight_inverse V (-Q.κ) Q.s
  have hnorm : ‖U‖ ≤ δ := by
    change ((wickJoinedReweight V Q.κ Q.s).normAt Q.κ Q.ρ Q.s).toReal ≤ δ
    rw [wickJoinedReweight_normAt _ _ _ _ Q.scale_pos.le, ← ENNReal.toReal_ofReal hδ]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
  refine ⟨x, hEq, rfl, ?_⟩
  simpa only [x, Prod.norm_def, norm_zero, max_le_iff] using And.intro hnorm hδ

end TiltedIsing.Impl.RG.Packet3
