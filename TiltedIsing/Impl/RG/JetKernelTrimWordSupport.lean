-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimCoefficients
public import TiltedIsing.Impl.RG.JetKernelWordMass
import Mathlib.Tactic

/-!
# Exact output derivative orders of the Taylor coefficients
 The finite-word
selection in the constructed coefficients forces exactly two
quadratic derivatives or exactly one quartic derivative.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The derivative word of one quartic telescope branch. -/
@[expose] def jetQuarticTaylorWord (j : Fin 3) (e : Fin 2) : Fin 4 → JetMultiIndex :=
  fun i => if i = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero

/-- A quartic telescope branch has exactly one derivative. -/
theorem jetQuarticTaylorWord_order (j : Fin 3) (e : Fin 2) :
    (∑ i, (jetQuarticTaylorWord j e i).order) = 1 := by
  have he : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  have hz : JetMultiIndex.zero.order = 0 := rfl
  simp only [jetQuarticTaylorWord, apply_ite JetMultiIndex.order, he, hz]
  simp

/-- The quartic coefficient is zero outside its exact first-derivative
output sector, before exterior projection. -/
theorem JetKernel.quarticTrimCoefficient_eq_zero_of_order_ne_one
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 4 → JetLeg) (ha : jetWordOrder a ≠ 1) (x : Fin 4 → ℤ × ℤ) :
    K.quarticTrimCoefficient D k a x = 0 := by
  unfold quarticTrimCoefficient
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with h
  · exfalso
    apply ha
    calc
      jetWordOrder a = ∑ i, (jetQuarticTaylorWord j e i).order := by
        unfold jetWordOrder
        apply Finset.sum_congr rfl
        intro i _
        rw [h i]
        rfl
      _ = 1 := jetQuarticTaylorWord_order j e
  · rfl

/-- The quadratic selector forces total output order two. -/
theorem jetQuadraticTaylor_output_order (a : Fin 2 → JetLeg)
    (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (hb : (∑ i, (b i).order) < 2)
    (hm : m.order = 2 - ∑ i, (b i).order)
    (h0 : (a 0).2 = b 0) (h1 : (a 1).2.val = (b 1).val + m.val) :
    jetWordOrder a = 2 := by
  have h1' : (a 1).2.order = (b 1).order + m.order := by
    simp only [JetMultiIndex.order, h1, Pi.add_apply, Finset.sum_add_distrib]
  simp only [Fin.sum_univ_two] at hb hm
  simp only [jetWordOrder, Fin.sum_univ_two, h0, h1']
  omega

/-- The quadratic coefficient is zero outside its exact second-order
output sector, including branches with a derivative on the first leg. -/
theorem JetKernel.quadraticTrimCoefficient_eq_zero_of_order_ne_two
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (ha : jetWordOrder a ≠ 2) (y : ℤ × ℤ) :
    K.quadraticTrimCoefficient D k a y = 0 := by
  unfold quadraticTrimCoefficient
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro m _
  split_ifs with h
  · exact False.elim (ha (jetQuadraticTaylor_output_order a b m h.1 h.2.1 h.2.2.1 h.2.2.2))
  · rfl

end TiltedIsing.Impl.RG
