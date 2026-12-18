-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialChannel
import Mathlib.Tactic

/-! # First infrared vacuum allocations with ordinary and sourced children -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- The right-hand side of the pinned marked child estimate, using
the common marked-norm budget (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] noncomputable def sourceRGInitialMarkedChildBudget
    (c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (B : ℝ≥0∞) (f m : ℕ) : ℝ :=
  ((ENNReal.ofReal (min 1 c.val ^ f * (ρ : ℝ) ^ m))⁻¹ *
    ((2 : ℝ≥0∞) ^ f * (f.factorial : ℝ≥0∞) * (4 * B))).toReal

/-- The exact child evaluated on its allocated source tuple. An ordinary
child carries the sampled source-free input. A marked child carries
the Taylor derivative in the labelled directions (§5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def sourceRGMixedInitialChild
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ} {f m : ℕ}
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (V : JetKernel p) (mask : (Fin f → JetLeg) → Prop)
    (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ)
    (e : Fin m → CoefficientRgEdge) : ℂ :=
  if mask α then
    if m = 0 then V.value f α x
    else coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A f α x) e
  else 0

/-- The pinned mass of an initial child, with the ordinary reserve for an
empty allocation and the marked reserve for a nonempty allocation. -/
theorem sourceRGMixedInitialChild_mass_le_of_budgets
    [LinearOrder FieldOccurrence] {m : ℕ} (typ : Fin m → Fin 3)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c ρm ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hU : (sourceRGSampledSourceFreeInput D g H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (f n : ℕ) (hf : f = n + 2)
    (mask : (Fin f → JetLeg) → Prop) :
    let s := infraredScale D.shell 0
    let U := sourceRGSampledSourceFreeInput D g H V 0
    let P := {y : Fin f → JetLeg × (ℤ × ℤ) // (y ⟨0, by omega⟩).2 = 0}
    let row (z : P × (Fin m → ℤ × ℤ)) :=
      let α := fun j => (z.1.val j).1
      let x := fun j => (z.1.val j).2
      let e := fun j => (selectedPatchFourierCoord (z.2 j), typ j)
      let X := Set.range (fun j => rgIntegerDisplacement (x j)) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedInitialChild w U mask α x e‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ (∑' z, row z) ≤
      if m = 0 then f.factorial *
        (U.maskedDegreeNorm κ s n (fun α => mask (fun i => α (Fin.cast hf i)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B f m := by
  subst f
  intro s U P row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_cases hm : m = 0
  · subst m
    let E : (P × (Fin 0 → ℤ × ℤ)) ≃ P := Equiv.prodUnique P (Fin 0 → ℤ × ℤ)
    obtain ⟨hS, hMass⟩ := hU.maskedDegree_pinnedSourceMass_le hκ hρ hs n ⟨0, by omega⟩ mask
    let F (z : P) :=
      ‖if mask (fun i => (z.val i).1) then (U.rescaleJets s).value (n + 2)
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
    simpa only [F, U, s, ite_true, Fin.cast_eq_self] using hMass
  · let F (z : P × (Fin m → ℤ × ℤ)) :=
      let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖coefficientRgSourceTupleReadout
        (fun E A => coefficientRgFirstStepSourceField w D.shell.p (F := E) A (n + 2)
          (fun j => (z.1.val j).1) (fun j => (z.1.val j).2))
        (fun j => (selectedPatchFourierCoord (z.2 j), typ j))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hmj : Summable F ∧ (∑' z, F z) ≤
        sourceRGInitialMarkedChildBudget c ρm (firstBulkSourceMarkedNorm w a c ρm) (n + 2) m :=
      coefficientRgFirstStepSourceField_fixedTypeChannelMass_le_of_markedNorm
        w a c ρm hρm (hw.trans_lt hB) D.shell.p (n + 1) m typ κ s hκ hs.le hScale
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

end TiltedIsing.Impl.RG

end
