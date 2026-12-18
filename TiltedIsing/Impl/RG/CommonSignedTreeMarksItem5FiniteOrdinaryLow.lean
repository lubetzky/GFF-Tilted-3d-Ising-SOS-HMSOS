-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredOrdinaryChange
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootRead

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimChange
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import Mathlib.Tactic

/-! # The finite ordinary trim reads only its bounded-degree mask -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private def item5LowWindow (P : (n : ℕ) → Finset (RGAnchoredPositionTuple n))
    (n : ℕ) : Finset (RGAnchoredPositionTuple n) :=
  if n = 1 ∨ n = 3 then P n else ∅

private theorem item5_lowWindow_closed {P} (hP : PlaneClosed P) : PlaneClosed (item5LowWindow P) := by
  intro k π x
  by_cases h : k = 1 ∨ k = 3
  · simpa only [item5LowWindow, ite_eq_left h] using hP k π x
  · simp only [item5LowWindow, ite_eq_right h, Finset.notMem_empty]

private theorem item5_lowWindow_finiteAt {p P} (hP : PlaneClosed P) (K : JetKernel p)
    (κ b s : ℝ) : (planeWindowMask (item5_lowWindow_closed hP) K).FiniteAt κ b s := by
  let L := planeWindowMask (item5_lowWindow_closed hP) K
  change L.normAt κ b s < ⊤
  unfold JetKernel.normAt
  rw [tsum_eq_sum (s := Finset.range 3)]
  · apply ENNReal.sum_lt_top.mpr
    intro n _
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    unfold JetKernel.degreeNorm
    apply ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro a _
    rw [L.sectorNorm_eq_at κ s (n + 1) a 0]
    simp only [add_zero]
    rw [tsum_eq_sum (s := item5LowWindow P (n + 1))]
    · exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
    · intro x hx
      have hanchor : anchorFields x.val = x := by
        apply Subtype.ext
        funext i
        simp [anchorFields, x.property]
      simp only [L, planeWindowMask, planeWindowContains, hanchor, ite_eq_right hx, norm_zero,
        zero_mul, ENNReal.ofReal_zero]
  · intro n hn
    have h : ¬ (n + 1 = 1 ∨ n + 1 = 3) := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hzero (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) : L.value (n + 2) a x = 0 := by
      simp only [L, planeWindowMask, planeWindowContains, item5LowWindow, ite_eq_right h,
        Finset.notMem_empty, ite_false]
    rw [L.degreeNorm_eq_zero_of_value_zero κ s n hzero, mul_zero]

private theorem item5_trimRelative_low_congr [JetSamplingKernel] {p} (K L : JetKernel p)
    (h₂ : K.value 2 = L.value 2) (h₄ : K.value 4 = L.value 4) (A : InfraredShellData) (k : ℕ) :
    K.trimRelativeCoefficients A k = L.trimRelativeCoefficients A k := by
  funext n a x
  rcases n with _ | _ | _ | _ | n <;>
    simp only [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
      JetKernel.quarticTrimCoefficient, h₂, h₄]

private theorem item5_localReadout_low_congr {p} (K L : JetKernel p)
    (h₂ : K.value 2 = L.value 2) (h₄ : K.value 4 = L.value 4) (s : ℝ) :
    K.localReadout s = L.localReadout s := by
  unfold JetKernel.localReadout
  have h₂' : K.symbol 1 = L.symbol 1 := by
    funext a q
    simp only [JetKernel.symbol, h₂]
  have h₄' : K.symbol 3 = L.symbol 3 := by
    funext a q
    simp only [JetKernel.symbol, h₄]
  rw [h₂', h₄']

private theorem item5_remCorrection_low_congr (D : KernelChart) (k : ℕ) (K L : JetKernel D.p)
    (h₂ : K.value 2 = L.value 2) (h₄ : K.value 4 = L.value 4) :
    (D.rem k K).add (K.retainIrrelevant.smul (-1)) =
      (D.rem k L).add (L.retainIrrelevant.smul (-1)) := by
  let sampler := D.sampler
  cases hc : D.loc with
  | taylor =>
    have hT := item5_trimRelative_low_congr K L h₂ h₄ D.shell k
    apply JetKernel.ext_value
    funext n a x
    simp only [KernelChart.rem, hc, JetKernel.trim, hT, JetKernel.add, JetKernel.smul]
    ring
  | sine =>
    let J := (D.embed k (L.localReadout (infraredScale D.shell k))).smul (-1)
    have hr := item5_localReadout_low_congr K L h₂ h₄ (infraredScale D.shell k)
    have h₂' : (K.add J).value 2 = (L.add J).value 2 := by
      funext a x
      simp only [JetKernel.add, h₂]
    have h₄' : (K.add J).value 4 = (L.add J).value 4 := by
      funext a x
      simp only [JetKernel.add, h₄]
    have hT := item5_trimRelative_low_congr (K.add J) (L.add J) h₂' h₄' D.shell k
    apply JetKernel.ext_value
    funext n a x
    simp only [KernelChart.rem, hc, hr]
    change (((K.add J).trim D.shell k).add (K.retainIrrelevant.smul (-1))).value n a x =
      (((L.add J).trim D.shell k).add (L.retainIrrelevant.smul (-1))).value n a x
    simp only [JetKernel.trim, hT, JetKernel.retainIrrelevant_add]
    simp only [JetKernel.add, JetKernel.smul]
    ring

/-- A common finite ordinary trim is linear on kernel differences.
The same degree-two and degree-four masks suffice for its correction.
Their norm is finite by the finite sets of anchored positions. -/
theorem KernelChart.item5FiniteOrdinaryTrim_sub (D : KernelChart) (F : Item5JointWindow)
    (j : ℕ) (K L : JetKernel D.p)
    (hValid : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) :
    D.item5FiniteOrdinaryTrim F j (L.add (K.smul (-1))) =
      (D.item5FiniteOrdinaryTrim F j L).add ((D.item5FiniteOrdinaryTrim F j K).smul (-1)) := by
  let Q := planeWindowMask (item5_lowWindow_closed (F.ordinary_closed j)) (p := D.p)
  have hLow (A : JetKernel D.p) :
      D.item5FiniteOrdinaryTrim F j A =
        A.retainIrrelevant.add ((D.rem (j + 1) (Q A)).add ((Q A).retainIrrelevant.smul (-1))) := by
    unfold KernelChart.item5FiniteOrdinaryTrim
    apply congrArg (A.retainIrrelevant.add)
    apply item5_remCorrection_low_congr
    · funext a x
      simp only [Q, planeWindowMask, planeWindowContains, item5LowWindow, true_or, ite_true]
      by_cases h : anchorFields x ∈ F.ordinary j 1 <;> simp only [h, ite_true, ite_false]
    · funext a x
      simp only [Q, planeWindowMask, planeWindowContains, item5LowWindow, or_true, ite_true]
      by_cases h : anchorFields x ∈ F.ordinary j 3 <;> simp only [h, ite_true, ite_false]
  have hQ (A : JetKernel D.p) : (Q A).FiniteAt 1 1 (infraredScale D.shell (j + 1)) :=
    item5_lowWindow_finiteAt (F.ordinary_closed j) A 1 1 _
  simp only [hLow, Q, item5_planeWindowMask_add, item5_planeWindowMask_smul]
  rw [D.item4_rem_add_of_finiteAt (hQ L) ((hQ K).smul (-1))
    zero_lt_one zero_lt_one (j + 1) rfl hValid, D.rem_smul]
  simp only [JetKernel.retainIrrelevant_add, item5_retainIrrelevant_smul]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.add, JetKernel.smul]
  ring

/-- The empty allocation reassembles through its fixed ordinary trim
on every common centered window. The only analytic input here is the
chart's validity for the fixed sampler at the outgoing scale. -/
theorem Item5CenteredState.next_ordinary_sub_eq_addressed {D : KernelChart} {j : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g g' : JetKernelOneStepPairingData D.p)
    (hValid : @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) :
    ((W.next H' Γ' F g').ordinary).add (((V.next H Γ F g).ordinary).smul (-1)) =
      D.item5FiniteOrdinaryTrim F j
        (((D.input H' (W.ordinaryInput H')).add ((D.input H (V.ordinaryInput H)).smul (-1))).add
          (JetKernel.ofRelative D.p
            (fun n a x => V.addressedContraction W H H' Γ Γ' (F.lattice j) g g' [] (n + 1) a x.val))) := by
  simp only [Item5CenteredState.next]
  rw [← D.item5FiniteOrdinaryTrim_sub F j _ _ hValid,
    V.ordinaryField_sub_eq_centeredChange W H H' Γ Γ' (F.lattice j) g g',
    V.addressedContraction_eq]

end TiltedIsing.Impl.RG.Packet3
