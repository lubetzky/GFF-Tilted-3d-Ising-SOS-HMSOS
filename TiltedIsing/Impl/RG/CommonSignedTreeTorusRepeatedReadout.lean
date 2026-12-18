-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelTorus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Repeated source coordinates of the sampled bulk polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped BigOperators

private theorem repeatedReadout_eq_line {E : Finset CoefficientRgEdge}
    (f : CoefficientRgFiniteSource E → ℂ) (m : ℕ) (e : E) (hf : ContDiff ℂ m f) :
    coefficientRgSourceTaylorReadout f (fun _ : Fin m => e) =
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (fun t : ℂ => f (t • Pi.single e 1)) 0 := by
  let L : ℂ →L[ℂ] CoefficientRgFiniteSource E :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single e 1)
  have h := L.iteratedFDeriv_comp_right hf 0 (i := m) le_rfl
  have he := congrArg (fun D : ContinuousMultilinearMap ℂ (fun _ : Fin m => ℂ) ℂ =>
    D (fun _ => 1)) h
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const_one, one_smul, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero] at he
  exact congrArg (((m.factorial : ℂ)⁻¹) * ·) (by
    simpa only [L, Function.comp_def, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul] using he.symm)

private theorem orderedSourcePolynomial_contDiff {E : Finset CoefficientRgEdge}
    {k m : ℕ} (c : (Fin k → E) → ℂ) :
    ContDiff ℂ m (fun A : CoefficientRgFiniteSource E =>
      ∑ w, (∏ i, A (w i)) * c w) := by
  apply ContDiff.sum
  intro w _
  exact (contDiff_prod fun i _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (w i)).contDiff).mul
    contDiff_const

private theorem orderedSourcePolynomial_on_line {E : Finset CoefficientRgEdge}
    {k : ℕ} (c : (Fin k → E) → ℂ) (e : E) (t : ℂ) :
    (∑ w, (∏ i, (t • Pi.single e (1 : ℂ)) (w i)) * c w) =
      t ^ k * c (fun _ => e) := by
  rw [Finset.sum_eq_single (fun _ => e)]
  · simp
  · intro w _ hw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ e := by
      by_contra! h
      exact hw (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi]), zero_mul]
  · simp

/-- The second ordered Taylor readout of a quadratic source polynomial at
two copies of the same edge. The two derivatives cancel the order factorial. -/
theorem repeatedReadout_quadratic {E : Finset CoefficientRgEdge} (e : E) (c₀ : ℂ)
    (c₁ : (Fin 1 → E) → ℂ) (c₂ : (Fin 2 → E) → ℂ) :
    coefficientRgSourceTaylorReadout (fun A : CoefficientRgFiniteSource E =>
      c₀ + ((∑ w, (∏ i, A (w i)) * c₁ w) + ∑ w, (∏ i, A (w i)) * c₂ w))
      (fun _ : Fin 2 => e) = c₂ (fun _ => e) := by
  have hf : ContDiff ℂ 2 (fun A : CoefficientRgFiniteSource E =>
      c₀ + ((∑ w, (∏ i, A (w i)) * c₁ w) + ∑ w, (∏ i, A (w i)) * c₂ w)) :=
    contDiff_const.add ((orderedSourcePolynomial_contDiff c₁).add (orderedSourcePolynomial_contDiff c₂))
  rw [repeatedReadout_eq_line _ 2 e hf]
  simp_rw [orderedSourcePolynomial_on_line _ e]
  rw [iteratedDeriv_const_add (by decide)]
  have hs (k : ℕ) (c : ℂ) : ContDiffAt ℂ 2 (fun t : ℂ => t ^ k * c) 0 :=
    ((contDiff_id.pow k).mul contDiff_const).contDiffAt
  rw [iteratedDeriv_fun_add (hs 1 _) (hs 2 _)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  norm_num <;> ring

/-- The repeated coordinate of the sampled positive-source polynomial
is the sum over relative images of the second label. This includes the
zero image. The retained field phase and exterior factorial are those of
the original grid sampler. -/
theorem GridModes.sourceValue_repeatedReadout {n : ℕ} (F : GridModes n)
    (j : ℕ) {E : Finset CoefficientRgEdge} (U : SourceWord → Raw)
    (e : E) (b : Finset (Fin (2*n))) :
    let Y := {a : CoefficientRgEdge //
      a.2 = e.val.2 ∧ anchor a - anchor e.val ∈ F.period}
    coefficientRgSourceTaylorReadout
      (fun A => (monomialBasis n).coord b (F.sourceValue 2 j E A U))
      (fun _ : Fin 2 => e) =
      ∑' v : Y, (monomialBasis n).coord b (F.source j (U [e.val, v.val])) := by
  intro Y
  let c {k : ℕ} (w : Fin (k+1) → E) :=
    ∑' v : (i : Fin k) → {a : CoefficientRgEdge //
      a.2 = (w i.succ).val.2 ∧ anchor a - anchor (w i.succ).val ∈ F.period},
      (monomialBasis n).coord b
        (F.source j (U ((w 0).val :: List.ofFn (fun i => (v i).val))))
  have hpoly (A : CoefficientRgFiniteSource E) :
      (monomialBasis n).coord b (F.sourceValue 2 j E A U) =
        (∑ w, (∏ i, A (w i)) * c (k := 0) w) + ∑ w, (∏ i, A (w i)) * c (k := 1) w := by
    unfold GridModes.sourceValue
    rw [map_sum, Finset.sum_eq_single b]
    · simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        map_smul, smul_eq_mul, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  simp_rw [hpoly]
  have h := repeatedReadout_quadratic e 0 (c (k := 0)) (c (k := 1))
  rw [show (fun (A : CoefficientRgFiniteSource E) =>
      (∑ w, (∏ i, A (w i)) * c (k := 0) w) + ∑ w, (∏ i, A (w i)) * c (k := 1) w) =
      (fun A => 0 + ((∑ w, (∏ i, A (w i)) * c (k := 0) w) +
        ∑ w, (∏ i, A (w i)) * c (k := 1) w)) from funext fun _ => (zero_add _).symm, h]
  unfold c
  exact (Equiv.funUnique (Fin 1) Y).tsum_eq
    (fun v => (monomialBasis n).coord b (F.source j (U [e.val, v.val])))

end TiltedIsing.Impl.RG.Packet3

