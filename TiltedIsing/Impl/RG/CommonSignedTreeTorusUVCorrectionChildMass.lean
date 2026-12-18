-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialMass
import Mathlib.Tactic

/-! # Child mass of the untrimmed inputs to the cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal NNReal

/-- In the cutoff correction, the ordinary child is the untrimmed
compensated outer kernel. The nonempty child is the ordered marked
first-step coefficient. This uses the outer-scale spatial and degree
weights needed by the correction itself. The ordinary mask remains
inside the norm; the marked child retains every source offset.
§5.4.1 [`sec:infrared-scales`]. -/
theorem physicalUVCorrection_child_mass_le_of_outerBudgets
    [LinearOrder FieldOccurrence] {m : ℕ} (typ : Fin m → Fin 3)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c ρm ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (f n : ℕ) (hf : f = n + 2)
    (mask : (Fin f → JetLeg) → Prop) :
    let s := infraredScale O.shell 0
    let P := {y : Fin f → JetLeg × (ℤ × ℤ) // (y ⟨0, by omega⟩).2 = 0}
    let row (z : P × (Fin m → ℤ × ℤ)) :=
      let α := fun j => (z.1.val j).1
      let x := fun j => (z.1.val j).2
      let e := fun j => (selectedPatchFourierCoord (z.2 j), typ j)
      let X := Set.range (fun j => rgIntegerDisplacement (x j)) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedInitialChild w V mask α x e‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ (∑' z, row z) ≤
      if m = 0 then f.factorial *
        (V.maskedDegreeNorm κ s n (fun α => mask (fun i => α (Fin.cast hf i)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B f m := by
  subst f
  intro s P row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  by_cases hm : m = 0
  · subst m
    let E : (P × (Fin 0 → ℤ × ℤ)) ≃ P := Equiv.prodUnique P (Fin 0 → ℤ × ℤ)
    obtain ⟨hS, hMass⟩ := hU.maskedDegree_pinnedSourceMass_le hκ hρ hs n ⟨0, by omega⟩ mask
    let F (z : P) :=
      ‖if mask (fun i => (z.val i).1) then (V.rescaleJets s).value (n + 2)
        (fun i => (z.val i).1) (fun i => (z.val i).2) else 0‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun i => rgIntegerDisplacement (z.val i).2)))
    have hEq : row = F ∘ E := by
      funext z
      dsimp only [row, F, Function.comp_apply, E, Equiv.prodUnique_apply, sourceRGMixedInitialChild]
      simp only [ite_true, Set.range_eq_empty, Set.union_empty]
      by_cases hmask : mask (fun j => (z.1.val j).1) <;>
        simp only [hmask, ite_true, ite_false, JetKernel.rescaleJets, mul_zero]
    rw [hEq]
    refine ⟨E.summable_iff.mpr hS, (E.tsum_eq F).trans_le ?_⟩
    simpa only [F, s, ite_true, Fin.cast_eq_self] using hMass
  · let F (z : P × (Fin m → ℤ × ℤ)) :=
      let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖coefficientRgSourceTupleReadout
        (fun E A => coefficientRgFirstStepSourceField w O.shell.p (F := E) A (n + 2)
          (fun j => (z.1.val j).1) (fun j => (z.1.val j).2))
        (fun j => (selectedPatchFourierCoord (z.2 j), typ j))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hmj : Summable F ∧ (∑' z, F z) ≤
        sourceRGInitialMarkedChildBudget c ρm (firstBulkSourceMarkedNorm w a c ρm) (n + 2) m :=
      coefficientRgFirstStepSourceField_fixedTypeChannelMass_le_of_markedNorm
        w a c ρm hρm (hw.trans_lt hB) O.shell.p (n + 1) m typ κ s hκ hs.le hScale
    have hdom (z) : row z ≤ F z := by
      dsimp only [row, F, sourceRGMixedInitialChild]
      simp only [hm, ite_false]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      split_ifs
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs₁)
      · simp only [mul_zero, norm_zero]
        exact norm_nonneg _
    have hrow := hmj.1.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hdom
    refine ⟨hrow, (hrow.tsum_le_tsum hdom hmj.1).trans (hmj.2.trans ?_)⟩
    simp only [hm, ite_false, sourceRGInitialMarkedChildBudget]
    let cost := ENNReal.ofReal (min 1 c.val ^ (n + 2) * (ρm : ℝ) ^ m)
    have hcost : cost ≠ 0 := (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos (lt_min one_pos c.property) _) (pow_pos (by exact_mod_cast hρm) _))).ne'
    have hTop : cost⁻¹ * ((2 : ℝ≥0∞) ^ (n + 2) *
        ((n + 2).factorial : ℝ≥0∞) * (4 * B)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcost)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
          (ENNReal.natCast_ne_top _)) (ENNReal.mul_ne_top (by norm_num) hB.ne))
    exact ENNReal.toReal_mono hTop (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl hw)))

end TiltedIsing.Impl.RG.Packet3

