-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExhaustionEnvelope
import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # Ordinary receiving contact terms on the primitive lattice prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Preparing the ordinary successor cancels the prescribed kinetic term in the incoming kernel.
The trimmed Gaussian output and the prescribed mass and slope use the outgoing divisor.
The prescribed quartic is inserted in its receiving units. -/
theorem routeB_sourcePrepared_succ_nil_split {D : KernelChart}
    (Q : Item5PrimitivePrefix D) (j f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt) :
    let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      (D.input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    let c := (Q.history (j+1)).1
    Q.sourcePrepared (j+1) [] f a x =
      ((1 + (Q.history (j+1)).2)⁻¹) ^ (f/2) *
        ((D.rem (j+1) B).value f a x + (D.embed (j+1) ⟨c.1,c.2.1,0⟩).value f a x) +
        (jetLocalQuartic D.p c.2.2).value f a x := by
  intro B c
  simp only [sourcePrepared, KernelChart.sourceInput, state, ordinaryPrefix, KernelChart.next,
    KernelChart.input, KernelChart.oldLocal, KernelChart.z, JetKernel.add, JetKernel.smul,
    JetKernel.normalize, Fin.val_last, Nat.succ_ne_zero, ite_false, B, c]
  ring

/-- The ordinary receiving kernel above quartic degree is the untrimmed Gaussian coefficient
times its outgoing field divisor. In these sectors the Taylor trim and all prescribed contacts
are absent from the actual recurrence. -/
theorem routeB_sourcePrepared_succ_nil_of_four_lt {D : KernelChart}
    (Q : Item5PrimitivePrefix D) (hD : D.loc = .taylor)
    (j f : ℕ) (hf : 4 < f) (a : Fin f → JetLeg) (x : Fin f → Pt) :
    Q.sourcePrepared (j+1) [] f a x =
      ((1 + (Q.history (j+1)).2)⁻¹) ^ (f/2) *
        orderedField (Q.paired j) (Q.sourcePrepared j) [] f a x := by
  letI : JetSamplingKernel := D.sampler
  rw [Q.routeB_sourcePrepared_succ_nil_split j f a x, Q.orderedField_nil_eq_ordinaryIntegration]
  simp only [KernelChart.rem, KernelChart.embed, hD]
  rw [JetKernel.trim_value_of_degree_ne _ _ _ f (by omega) (by omega),
    JetKernel.localize_value_eq_zero_of_four_lt _ _ _ f hf]
  have hQuartic : (jetLocalQuartic D.p (Q.history (j+1)).1.2.2).value f a x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite, show f ≠ 4 by omega]
  rw [hQuartic, add_zero, add_zero]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
