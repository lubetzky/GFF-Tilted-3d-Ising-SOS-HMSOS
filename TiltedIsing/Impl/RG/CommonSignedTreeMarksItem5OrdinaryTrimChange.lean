-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFiniteChange
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixLinear

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import Mathlib.Tactic

/-! # Sending the ordinary change through its fixed finite trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_planeWindowMask_add {p P} (hP : PlaneClosed P) (K L : JetKernel p) :
    planeWindowMask hP (K.add L) = (planeWindowMask hP K).add (planeWindowMask hP L) := by
  apply JetKernel.ext_value
  funext n a x
  simp only [planeWindowMask, JetKernel.add]
  split <;> simp

private theorem item5_planeWindowMask_smul {p P} (hP : PlaneClosed P) (K : JetKernel p) (c : ℂ) :
    planeWindowMask hP (K.smul c) = (planeWindowMask hP K).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [planeWindowMask, JetKernel.smul]
  split <;> simp

private theorem item5_retainIrrelevant_smul {p} (K : JetKernel p) (c : ℂ) :
    (K.smul c).retainIrrelevant = (K.retainIrrelevant).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.retainIrrelevant, JetKernel.smul]
  split <;> simp

/-- Apply the same fixed ordinary sampling and readout windows to a
signed difference. Both masked endpoints have finite norm by the
literal mask comparison. Linearity is through the actual fixed
trim, including the sine subtraction before sampling. -/
theorem KernelChart.item5FiniteOrdinaryTrim_sub_of_finiteAt (D : KernelChart)
    (F : Item5JointWindow) (j : ℕ) (K L : JetKernel D.p) (κ b : ℝ)
    (hκ : 0 < κ) (hb : 0 < b)
    (hV : @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (hK : K.FiniteAt κ b (infraredScale D.shell (j + 1)))
    (hL : L.FiniteAt κ b (infraredScale D.shell (j + 1))) :
    D.item5FiniteOrdinaryTrim F j (L.add (K.smul (-1))) =
      (D.item5FiniteOrdinaryTrim F j L).add ((D.item5FiniteOrdinaryTrim F j K).smul (-1)) := by
  let P := F.ordinary_closed j
  let W := planeWindowMask P (p := D.p)
  have hW (A : JetKernel D.p) (hA : A.FiniteAt κ b (infraredScale D.shell (j + 1))) :
      (W A).FiniteAt κ b (infraredScale D.shell (j + 1)) :=
    (planeWindowMask_normAt_le P A _ _ _).trans_lt hA
  have hsum : W (L.add (K.smul (-1))) = (W L).add ((W K).smul (-1)) := by
    unfold W
    rw [item5_planeWindowMask_add, item5_planeWindowMask_smul]
  change (L.add (K.smul (-1))).retainIrrelevant.add
      ((D.rem (j + 1) (W (L.add (K.smul (-1))))).add
        ((W (L.add (K.smul (-1)))).retainIrrelevant.smul (-1))) =
    (L.retainIrrelevant.add ((D.rem (j + 1) (W L)).add ((W L).retainIrrelevant.smul (-1)))).add
      ((K.retainIrrelevant.add ((D.rem (j + 1) (W K)).add
        ((W K).retainIrrelevant.smul (-1)))).smul (-1))
  rw [hsum, D.item4_rem_add_of_finiteAt (hW L hL) ((hW K hK).smul (-1))
    hκ hb (j + 1) rfl hV, D.rem_smul]
  simp only [JetKernel.retainIrrelevant_add, item5_retainIrrelevant_smul]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.add, JetKernel.smul]
  ring

end TiltedIsing.Impl.RG.Packet3
