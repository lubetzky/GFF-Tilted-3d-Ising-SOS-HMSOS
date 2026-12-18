-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredInherited

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimChange
import Mathlib.Tactic

/-! # The signed empty-allocation change on the ordinary prefix -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_ofRelative_sub (p : Fin 2 → ℝ × ℝ)
    (K L : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) :
    JetKernel.ofRelative p (fun n a x => L n a x - K n a x) =
      (JetKernel.ofRelative p L).add ((JetKernel.ofRelative p K).smul (-1)) := by
  have h : jetRestoreRelative p (fun n a x => L n a x - K n a x) =
      fun n a x => jetRestoreRelative p L n a x - jetRestoreRelative p K n a x := by
    funext n a x
    cases n with
    | zero => simp only [jetRestoreRelative, sub_self]
    | succ n =>
      simp only [jetRestoreRelative]
      split_ifs <;> simp only [sub_mul, sub_self]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.ofRelative, JetKernel.ofOrdered, h, jetAntisymmetrize,
    JetKernel.add, JetKernel.smul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The empty allocation propagates the same centered Wick changes, with
the ordinary exterior projection and the chart character restored. -/
theorem Item5CenteredState.ordinaryField_sub_eq_centeredChange {D : KernelChart} {j : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) :
    (W.ordinaryField H' Γ' F g').add ((V.ordinaryField H Γ F g).smul (-1)) =
      ((D.input H' (W.ordinaryInput H')).add ((D.input H (V.ordinaryInput H)).smul (-1))).add
        (JetKernel.ofRelative D.p
          (fun n a x => V.unalternatedChange W H H' Γ Γ' F g g' [] (n + 1) a x.val)) := by
  rw [V.unalternatedChange_eq_sub W H H' Γ Γ' F g g' []]
  simp only [Item5CenteredState.ordinaryField, sourceRGRawSub, item5_ofRelative_sub]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.add, JetKernel.smul]
  ring

/-- The fixed ordinary trim reassembles the signed centered change.
The finite-norm hypotheses concern the two outputs before that trim. -/
theorem Item5CenteredState.next_ordinary_sub_of_finiteAt {D : KernelChart} {j : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g g' : JetKernelOneStepPairingData D.p) (κ b : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hValid : @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (hV : (V.ordinaryField H Γ (F.lattice j) g).FiniteAt κ b (infraredScale D.shell (j + 1)))
    (hW : (W.ordinaryField H' Γ' (F.lattice j) g').FiniteAt κ b (infraredScale D.shell (j + 1))) :
    ((W.next H' Γ' F g').ordinary).add (((V.next H Γ F g).ordinary).smul (-1)) =
      D.item5FiniteOrdinaryTrim F j
        (((D.input H' (W.ordinaryInput H')).add ((D.input H (V.ordinaryInput H)).smul (-1))).add
          (JetKernel.ofRelative D.p
            (fun n a x => V.unalternatedChange W H H' Γ Γ' (F.lattice j) g g' [] (n + 1) a x.val))) := by
  simp only [Item5CenteredState.next]
  rw [← D.item5FiniteOrdinaryTrim_sub_of_finiteAt F j _ _ κ b hκ hb hValid hV hW,
    V.ordinaryField_sub_eq_centeredChange W H H' Γ Γ' (F.lattice j) g g']

end TiltedIsing.Impl.RG.Packet3
