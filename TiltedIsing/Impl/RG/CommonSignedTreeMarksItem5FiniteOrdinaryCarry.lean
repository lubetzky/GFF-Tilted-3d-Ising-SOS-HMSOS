-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteOrdinaryLow
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteOrdinaryLow
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap

/-! # The inherited ordinary carry through the common finite trim -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_mask_isIrrelevant {p P} (hP : PlaneClosed P) {K : JetKernel p}
    (hK : K.IsIrrelevant) : (planeWindowMask hP K).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp [planeWindowMask, hK.1 a ha x]
  · intro a ha x
    simp [planeWindowMask, hK.2.1 a ha x]
  · intro a ha x
    simp [planeWindowMask, hK.2.2 a ha x]

/-- Both the masked projection correction and the unchanged part of the
finite ordinary trim are supported on irrelevant words. -/
theorem KernelChart.item5FiniteOrdinaryTrim_isIrrelevant (D : KernelChart)
    (F : Item5JointWindow) (j : ℕ) (K : JetKernel D.p) :
    (D.item5FiniteOrdinaryTrim F j K).IsIrrelevant := by
  let W := planeWindowMask (F.ordinary_closed j) K
  change (K.retainIrrelevant.add
    ((D.rem (j + 1) W).add (W.retainIrrelevant.smul (-1)))).IsIrrelevant
  have h := W.retainIrrelevant_isIrrelevant
  have hneg : (W.retainIrrelevant.smul (-1)).IsIrrelevant := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha x
      simp only [JetKernel.smul, h.1 a ha x, mul_zero]
    · intro a ha x
      simp only [JetKernel.smul, h.2.1 a ha x, mul_zero]
    · intro a ha x
      simp only [JetKernel.smul, h.2.2 a ha x, mul_zero]
  exact K.retainIrrelevant_isIrrelevant.add ((D.rem_isIrrelevant _ _).add hneg)

/-- An inherited irrelevant term passes the finite trim unchanged on
either chart. Only the finite degree-two and degree-four mask needs a
norm for the sine local readout. -/
theorem KernelChart.item5FiniteOrdinaryTrim_eq_of_isIrrelevant (D : KernelChart)
    (F : Item5JointWindow) (j : ℕ) {K : JetKernel D.p} (hK : K.IsIrrelevant) :
    D.item5FiniteOrdinaryTrim F j K = K := by
  let Q := planeWindowMask (item5_lowWindow_closed (F.ordinary_closed j)) K
  let W := planeWindowMask (F.ordinary_closed j) K
  have h₂ : W.value 2 = Q.value 2 := by
    funext a x
    by_cases hx : anchorFields x ∈ F.ordinary j 1
    all_goals simp [W, Q, planeWindowMask, planeWindowContains, item5LowWindow, hx]
  have h₄ : W.value 4 = Q.value 4 := by
    funext a x
    by_cases hx : anchorFields x ∈ F.ordinary j 3
    all_goals simp [W, Q, planeWindowMask, planeWindowContains, item5LowWindow, hx]
  have hQ : Q.IsIrrelevant := item5_mask_isIrrelevant _ hK
  have hrem : D.rem (j + 1) Q = Q := by
    cases hD : D.loc
    · simpa only [KernelChart.rem, hD] using
        @JetKernel.IsIrrelevant.trim_eq D.sampler _ Q hQ D.shell (j + 1)
    · have hs : 0 < infraredScale D.shell (j + 1) :=
        div_pos D.shell.dStar.property (by positivity)
      exact D.sineRem_eq_of_irrelevant_finiteAt hD _ Q hQ zero_lt_one zero_lt_one hs
        (item5_lowWindow_finiteAt (F.ordinary_closed j) K 1 1 _)
  change K.retainIrrelevant.add
    ((D.rem (j + 1) W).add (W.retainIrrelevant.smul (-1))) = K
  rw [item5_remCorrection_low_congr D (j + 1) W Q h₂ h₄, hrem, hQ.retainIrrelevant_eq,
    hK.retainIrrelevant_eq]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.smul]

/-- The actual finite projection of the normalized inherited terms
retains the joined carry gain for any selected subfamily. The input
kernels can come from different prefix windows at their birth scales. -/
theorem KernelChart.item5FiniteOrdinaryCarry_mass (D : KernelChart)
    (F : Item5JointWindow) (j : ℕ) {I : Type} (K : I → JetKernel D.p)
    (hK : ∀ i, (K i).IsIrrelevant) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (κ b : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    (∑' i, wickJoinedNormAt (D.item5FiniteOrdinaryTrim F j ((K i).normalize ζ)) κ b
      (infraredScale D.shell (j + 1))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
        ∑' i, wickJoinedNormAt (K i) κ b (infraredScale D.shell j) := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [D.item5FiniteOrdinaryTrim_eq_of_isIrrelevant F j ((hK i).normalize ζ),
    infraredScale_succ]
  exact wickJoinedNormAt_irrelevant_carry_bound (hK i) ζ hζ κ b _
    hκ hb (div_pos D.shell.dStar.property (by positivity))

end TiltedIsing.Impl.RG.Packet3
