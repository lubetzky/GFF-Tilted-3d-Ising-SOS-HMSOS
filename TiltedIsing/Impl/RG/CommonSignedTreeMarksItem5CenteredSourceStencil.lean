-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix
import Mathlib.Tactic

/-! # Actual coefficient probes of the singleton source trim -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The finite Taylor terms each read exactly one zero-jet coefficient
on the source-relative input word. The remaining term carries the
nonzero jets at their original relative coordinates. -/
theorem item5_finiteBilinearTrim_eq_samplingProbes [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (Z : Item5SamplingWindow)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    item5FiniteBilinearTrim D k Z K m x =
      (if m = (fun _ => JetMultiIndex.zero) then 0 else K m x) +
        ∑ i ∈ Z,
          if (sourceBilinearUnit i.2.1 i.2.2.1, sourceBilinearSample i.1 i.2.1 i.2.2.2) = (m, x)
          then K (fun _ => JetMultiIndex.zero) i.1 *
            sourceBilinearRow D k i.1 i.2.1 i.2.2.1 i.2.2.2
          else 0 := by
  classical
  have hz : zeroWord = (fun _ : Fin 2 => JetMultiIndex.zero) := rfl
  unfold item5FiniteBilinearTrim carried
  rw [hz]
  apply congrArg₂ (· + ·)
  · by_cases h : m = (fun _ => JetMultiIndex.zero) <;>
      simp only [h, ite_true, ite_false]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : taylorOutput i = (m, x)
    · have h' := h
      simp only [taylorOutput] at h'
      simp only [h, h', ite_true, taylorCoefficient, hz]
    · have h' := h
      simp only [taylorOutput] at h'
      simp only [h, h', ite_false]

/-- At degree two the singleton trim is exactly the alternating average
of the finite source-relative probes. Here the original absolute input
slots are restored before reading each carried or Taylor coefficient. -/
theorem KernelChart.item5FiniteSourceTrim_two_eq_samplingProbes (D : KernelChart)
    (k : ℕ) (Z : Item5SamplingWindow) (e : CoefficientRgEdge) (K : Raw)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
    D.item5FiniteSourceTrim k Z e K 2 l x =
      ((2 : ℕ).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 2),
        let m := fun i => (l (π i)).2
        let y := fun i => x (π i) - anchor e
        (Equiv.Perm.sign π : ℂ) *
          ((if m = (fun _ => JetMultiIndex.zero) then 0 else K 2 (l ∘ π) (x ∘ π)) +
            ∑ i ∈ Z,
              if (sourceBilinearUnit i.2.1 i.2.2.1, sourceBilinearSample i.1 i.2.1 i.2.2.2) = (m, y)
              then K 2 (fun p => ((l (π p)).1, JetMultiIndex.zero)) (fun p => i.1 p + anchor e) *
                @sourceBilinearRow D.sampler D.shell k i.1 i.2.1 i.2.2.1 i.2.2.2
              else 0) := by
  classical
  simp only [item5FiniteSourceTrim, sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector,
    dite_true, bilinear, sourceBilinearAlternating, jetKernelOneStepAlternating, Function.comp_apply,
    Prod.eta, sub_add_cancel, item5_finiteBilinearTrim_eq_samplingProbes, Function.comp_def]
  abel

/-- All other degrees are passed through the singleton trim without
sampling, so their child query is unchanged. -/
theorem KernelChart.item5FiniteSourceTrim_eq_of_degree_ne_two (D : KernelChart)
    (k : ℕ) (Z : Item5SamplingWindow) (e : CoefficientRgEdge) (K : Raw)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (hn : n ≠ 2) :
    D.item5FiniteSourceTrim k Z e K n a x = K n a x := by
  simp only [item5FiniteSourceTrim, sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector,
    dite_eq_right hn, sub_self, add_zero]

end TiltedIsing.Impl.RG.Packet3
