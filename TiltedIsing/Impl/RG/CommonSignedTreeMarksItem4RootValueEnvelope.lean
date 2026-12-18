-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrefixEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths

/-! # Transport the canonical prefix envelope to the full output chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The canonical prefix budget gives the common value-and-trim envelope
in the smaller output chart. -/
theorem Item4Pencil.ordinaryValueEnvelope_of_rootBudget
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (R : ℝ) {κ b : ℝ} (hκ : 0 ≤ κ)
    (hs : Qout.s = infraredScale D.shell (J + 1)) (hk : Qout.κ ≤ κ) (hb : Qout.ρ ≤ b)
    (F T : Item4RootIx J → Item4EndpointCoordinates D.p Qin J → JetKernelTreeFullSpace D.p Qout)
    (hF : ∀ x ∈ ball 0 R, ∀ i, (F i x).val = (P.roots x).term i ∧
      (T i x).val = D.rem (J + 1) ((P.roots x).term i))
    (v w : Item4RootIx J → ℝ) (hv : Summable v) (hw : Summable w)
    (hn : ∀ i, 0 ≤ v i ∧ 0 ≤ w i)
    (h : ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) R, ∀ i,
      let t := infraredScale D.shell (J + 1)
      let K := (P.roots x).term i
      K.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
      wickJoinedNormAt (D.rem (J + 1) K) κ b t ≤ ENNReal.ofReal (w i)) :
    ∃ e : Item4RootIx J → ℝ, Summable e ∧
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) R, ∀ i,
        ‖F i x‖ + ‖T i x‖ ≤ e i := by
  refine ⟨fun i => v i + w i, hv.add hw, ?_⟩
  intro x hx i
  have ha := h x hx i
  have ht : 0 < infraredScale D.shell (J + 1) := hs ▸ Qout.scale_pos
  have hF' : (F i x).val.normAt Qout.κ Qout.ρ Qout.s ≤ ENNReal.ofReal (v i) := by
    rw [(hF x hx i).1, hs]
    exact (item4_normAt_le_of_weights _ hk Qout.rho_pos.le hb ht).trans ha.1
  have hT' : (T i x).val.normAt Qout.κ Qout.ρ Qout.s ≤ ENNReal.ofReal (w i) := by
    rw [(hF x hx i).2, hs]
    exact (item4_normAt_le_of_weights _ hk Qout.rho_pos.le hb ht).trans
      ((wickNormAt_le_joinedNormAt _ _ _ _ hκ ht.le).trans ha.2)
  apply add_le_add
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF').trans_eq (ENNReal.toReal_ofReal (hn i).1)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT').trans_eq (ENNReal.toReal_ofReal (hn i).2)

end TiltedIsing.Impl.RG.Packet3
