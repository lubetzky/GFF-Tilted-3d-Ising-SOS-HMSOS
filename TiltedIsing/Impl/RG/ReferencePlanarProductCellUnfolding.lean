-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPeriodizationIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import all TiltedIsing.Impl.RG.AllOrderReferencePeriodizationIntegral

/-! # Unfolding all nonroot translations over the planar product cells -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The integral of a periodized function on the product of central cells
equals its full-space integral. Each coordinate can carry an independent
period shift. Absolute integrability justifies summing before integration. -/
theorem referencePlanar_integral_productCell_imageSum
    {I : Type*} [Fintype I] (L : ℝ) (hL : 0 < L)
    (g : (I → ℝ × ℝ) → ℂ) (hg : Integrable g) :
    let D := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (∫ x in D, ∑' z : I → ℤ × ℤ,
      g (x + fun i => referenceUV_imageDisplacement L (z i))) = ∫ x, g x := by
  classical
  intro D
  let toUnit (x : ℝ × ℝ) : Fin 2 → ℝ := ![x.1/L, x.2/L]
  let box (z : ℤ × ℤ) := toUnit ⁻¹' referenceSamplingCell z
  let C (z : I → ℤ × ℤ) := Set.univ.pi (fun i => box (z i))
  let v (z : I → ℤ × ℤ) (i : I) := referenceUV_imageDisplacement L (z i)
  have hm : Measurable toUnit := by unfold toUnit; fun_prop
  have hC (z : I → ℤ × ℤ) : MeasurableSet (C z) :=
    MeasurableSet.univ_pi (fun i => (referenceSamplingCell_measurable (z i)).preimage hm)
  have hshift (z : I → ℤ × ℤ) (x : I → ℝ × ℝ) : x + v z ∈ C z ↔ x ∈ C 0 := by
    have hunit (w : ℝ × ℝ) (k : ℤ × ℤ) :
        toUnit (w + referenceUV_imageDisplacement L k) =
          toUnit w + ![(k.1 : ℝ), (k.2 : ℝ)] := by
      ext j
      fin_cases j <;>
        simp [toUnit, referenceUV_imageDisplacement, add_div, hL.ne', mul_div_cancel_left₀]
    simp only [C, Set.mem_univ_pi, box, Set.mem_preimage, Pi.add_apply, v, Pi.zero_apply,
      hunit, referenceSamplingCell_shift]
    rfl
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hzw
    funext i
    by_contra hne
    exact (Set.disjoint_left.mp (referenceSamplingCell_disjoint hne))
      (Set.mem_univ_pi.mp hx i) (Set.mem_univ_pi.mp hy i)
  have hcover : (⋃ z, C z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hi (i : I) : ∃ z, toUnit (x i) ∈ referenceSamplingCell z := by
      apply Set.mem_iUnion.mp
      rw [referenceUV_samplingCells_iUnion]
      exact Set.mem_univ _
    choose z hz using hi
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_univ_pi.mpr hz⟩
  have hbox : box 0 = Ioc (-(L/2)) (L/2) ×ˢ Ioc (-(L/2)) (L/2) := by
    ext x
    simp only [box, Set.mem_preimage, referenceSamplingCell, Set.mem_ofPred_eq, toUnit,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_zero,
      Prod.snd_zero, Int.cast_zero, zero_sub, zero_add, Set.mem_prod, Set.mem_Ioc]
    rw [lt_div_iff₀ hL, div_le_iff₀ hL, lt_div_iff₀ hL, div_le_iff₀ hL]
    have hneg : -(1/2 : ℝ)*L = -(L/2) := by ring
    have hpos : (1/2 : ℝ)*L = L/2 := by ring
    rw [hneg, hpos]
  have hmD : (volume : Measure (I → ℝ × ℝ)).restrict D = volume.restrict (C 0) := by
    unfold D C
    simp only [volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext i
    have hclosed : Metric.closedBall (0 : ℝ × ℝ) (L/2) =
        Icc (-(L/2)) (L/2) ×ˢ Icc (-(L/2)) (L/2) := by
      rw [show (0 : ℝ × ℝ) = (0,0) from rfl, ← closedBall_prod_same]
      simp only [Real.closedBall_eq_Icc, zero_sub, zero_add]
    rw [Pi.zero_apply, hbox, hclosed]
    change ((volume : Measure ℝ).prod volume).restrict _ = (volume.prod volume).restrict _
    simp only [← Measure.prod_restrict, restrict_Ioc_eq_restrict_Icc]
  have htranslate (z : I → ℤ × ℤ) (f : (I → ℝ × ℝ) → ℂ) :
      (∫ x in C 0, f (x + v z)) = ∫ x in C z, f x := by
    rw [← integral_indicator (hC 0), ← integral_indicator (hC z)]
    have he : (C 0).indicator (fun x => f (x + v z)) =
        fun x => (C z).indicator f (x + v z) := by
      funext x
      by_cases hx : x ∈ C 0
      · rw [indicator_of_mem hx, indicator_of_mem ((hshift z x).mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hshift z x).mp hx)]
    rw [he]
    exact integral_add_right_eq_self _ _
  have hint (z : I → ℤ × ℤ) : Integrable (fun x => g (x + v z)) (volume.restrict (C 0)) :=
    (hg.comp_add_right _).integrableOn
  have hnorm (z : I → ℤ × ℤ) :
      (∫⁻ x in C 0, ‖g (x + v z)‖ₑ) = ∫⁻ x in C z, ‖g x‖ₑ := by
    have h := htranslate z (fun x => (‖g x‖ : ℂ))
    simp only [integral_complex_ofReal, Complex.ofReal_inj] at h
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hint z),
      ← ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
    exact congrArg ENNReal.ofReal h
  have hsum : (∑' z, ∫⁻ x in C 0, ‖g (x + v z)‖ₑ) ≠ ⊤ := by
    simp_rw [hnorm]
    rw [← lintegral_iUnion hC hdisj, hcover, Measure.restrict_univ]
    exact hg.hasFiniteIntegral.ne
  rw [hmD]
  change (∫ x in C 0, ∑' z, g (x + v z)) = _
  rw [integral_tsum (fun z => (hint z).aestronglyMeasurable) hsum]
  calc
    _ = ∑' z, ∫ x in C z, g x := tsum_congr (fun z => htranslate z g)
    _ = _ := by
      rw [← integral_iUnion hC hdisj hg.integrableOn, hcover, Measure.restrict_univ]

end TiltedIsing.Impl.RG
