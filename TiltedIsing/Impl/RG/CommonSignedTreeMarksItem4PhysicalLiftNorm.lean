-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import TiltedIsing.Impl.RG.JetKernelTreeFullChart

/-! # Norm bounds for the ordinary signed Banach lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- An absolutely summable kernel mass bounds the norm of its signed lift. -/
theorem item4Physical_norm_tsum_of_kernelMass {p : Fin 2 → ℝ × ℝ}
    {Q : JetKernelTreeNormParameters} {I : Type*} (F : I → JetKernelTreeFullSpace p Q)
    {B : ℝ} (hB : 0 ≤ B)
    (h : (∑' i, (F i).val.normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal B) :
    ‖∑' i, F i‖ ≤ B := by
  have hs : Summable (fun i => ‖F i‖) :=
    ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rwa [← jetKernelTreeFullSpace_sum_normAt Q F hs]

/-- The literal addressed kernel masses bound the two signed Banach
lifts on the reserve, in the corresponding full outgoing norm. -/
theorem Item4Pencil.action_remainder_norm_le_of_rootMass
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout J) {rWide r B M : ℝ}
    (hN : P.NormalReserve L rWide r) (hr : r ≤ rWide)
    {x : Item4EndpointCoordinates D.p Qin J} (hx : x ∈ ball 0 r)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hRaw : (∑' i, ((P.roots x).term i).normAt Qout.κ Qout.ρ Qout.s) ≤ ENNReal.ofReal B)
    (hTrim : (∑' i, (D.rem (J + 1) ((P.roots x).term i)).normAt Qout.κ Qout.ρ Qout.s) ≤
      ENNReal.ofReal M) :
    ‖L.action x‖ ≤ B ∧ ‖L.remainder x‖ ≤ M
    := by
  obtain ⟨_, hVal, _⟩ := hN
  have hv := hVal x (ball_subset_ball hr hx)
  refine ⟨item4Physical_norm_tsum_of_kernelMass (fun i => L.value i x) hB ?_,
    item4Physical_norm_tsum_of_kernelMass (fun i => L.trim i x) hM ?_⟩
  · simp_rw [fun i => (hv i).1]
    exact hRaw
  · simp_rw [fun i => (hv i).2]
    exact hTrim

end TiltedIsing.Impl.RG.Packet3
