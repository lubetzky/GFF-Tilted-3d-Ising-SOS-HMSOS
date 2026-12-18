-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralPhaseBessel
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralTraceFactor
import Mathlib.Tactic

/-! # Inserting a spatial weight into a retained Fourier matrix -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- The output factor uses only the modes on the support of the multiplier. -/
noncomputable def referenceLatticeChiralFourierFactorLeft {ι : Type*}
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ι → ℤ × ℤ)
    (g : ι → ℂ) (w : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => if g i = 0 then 0 else (w x : ℂ) * referenceLatticeChiralPhase B (k i) x)

/-- The input factor applies the reciprocal weight after the multiplier. -/
noncomputable def referenceLatticeChiralFourierFactorRight {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ι → ℤ × ℤ)
    (g : ι → ℂ) (a : (ℤ × ℤ) → ℂ) (w : (ℝ × ℝ) → ℝ)
    (x : ℝ × ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => (w x : ℂ)⁻¹ *
    ∑ l, (g l * a (k l - k j)) * conj (referenceLatticeChiralPhase B (k l) x))

/-- Orthogonality gives the exact product of the two Fourier factors
after integration and division by the physical area. -/
theorem referenceLatticeChiralFourierFactor_integral {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ι → ℤ × ℤ) (hk : Function.Injective k)
    (g : ι → ℂ) (a : (ℤ × ℤ) → ℂ) (w : (ℝ × ℝ) → ℝ) (hw : ∀ x, w x ≠ 0)
    (i j : ι) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeChiralFourierFactorLeft B k g w x i *
        referenceLatticeChiralFourierFactorRight B k g a w x j) =
      (referenceLatticeVolume B : ℂ) * (g i * a (k i - k j)) := by
  classical
  let μ := (volume : Measure (ℝ × ℝ)).restrict
    (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
  let P := fun l => referenceLatticeChiralPhase B (k l)
  let c := fun l => g l * a (k l - k j)
  by_cases hi : g i = 0
  · simp [referenceLatticeChiralFourierFactorLeft, PiLp.toLp_apply, hi]
  have hx (x : ℝ × ℝ) :
      referenceLatticeChiralFourierFactorLeft B k g w x i *
        referenceLatticeChiralFourierFactorRight B k g a w x j =
      ∑ l, c l * (P i x * conj (P l x)) := by
    simp only [referenceLatticeChiralFourierFactorLeft, referenceLatticeChiralFourierFactorRight,
      PiLp.toLp_apply, ite_eq_right hi]
    have hz : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x)
    rw [← mul_assoc, mul_right_comm (w x : ℂ), mul_inv_cancel₀ hz, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by dsimp [P, c]; ring)
  have hI (l : ι) : Integrable (fun x => c l * (P i x * conj (P l x))) μ := by
    have hP (m : ι) : Continuous (P m) := by unfold P referenceLatticeChiralPhase momentumPairing; fun_prop
    have hp (m : ι) (x : ℝ × ℝ) : ‖P m x‖ = 1 := by
      simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
    refine (integrable_const ‖c l‖).mono' (((hP i).mul (hP l).star).const_mul _).aestronglyMeasurable ?_
    filter_upwards with x
    simp [hp]
  simp_rw [hx]
  change (∫ x, ∑ l, c l * (P i x * conj (P l x)) ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun l _ => hI l)]
  have he (l : ι) : (∫ x, c l * (P i x * conj (P l x)) ∂μ) =
      if i = l then (referenceLatticeVolume B : ℂ) * c i else 0 := by
    rw [integral_const_mul]
    have h := referenceLatticeChiralPhase_cell_inner B hB (k i) (k l)
    change (∫ x, P i x * conj (P l x) ∂μ) = _ at h
    rw [h]
    by_cases hil : i = l
    · subst l
      simp [mul_comm]
    · have hkl : k i ≠ k l := fun hh => hil (hk hh)
      simp [hil, hkl]
  simp_rw [he]
  simp [c]

/-- The output factor spends exactly one copy of the localization weight
for each active Fourier mode. -/
theorem referenceLatticeChiralFourierFactorLeft_norm_sq {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ι → ℤ × ℤ)
    (g : ι → ℂ) (w : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) :
    ‖referenceLatticeChiralFourierFactorLeft B k g w x‖ ^ 2 =
      ((Finset.univ.filter fun i => g i ≠ 0).card : ℝ) * w x ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have he (i : ι) :
      ‖referenceLatticeChiralFourierFactorLeft B k g w x i‖ ^ 2 =
        if g i ≠ 0 then w x ^ 2 else 0 := by
    by_cases hi : g i = 0
    · simp [referenceLatticeChiralFourierFactorLeft, PiLp.toLp_apply, hi]
    · simp [referenceLatticeChiralFourierFactorLeft, PiLp.toLp_apply, hi,
        referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re, Complex.norm_real, sq_abs]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

/-- The input factor is the normalized Fourier readout of the weighted
spatial kernel applied to the source field. -/
theorem referenceLatticeChiralFourierFactorRight_eq_moment {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ι → ℤ × ℤ) (g : ι → ℂ) (w : (ℝ × ℝ) → ℝ) (A : (ℝ × ℝ) → ℂ)
    (hA : IntegrableOn A (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)))
    (x : ℝ × ℝ) (j : ι) :
    let V := (referenceLatticeVolume B : ℂ)
    let G := fun z => (∑ l, g l * referenceLatticeChiralPhase B (k l) z) / V
    referenceLatticeChiralFourierFactorRight B k g
      (fun p => referenceLatticeChiralFieldMoment B hB A p 0) w x j =
      (∫ y in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        conj (referenceLatticeChiralPhase B (k j) y) * ((w x : ℂ)⁻¹ * G (y - x) * A y)) := by
  intro V G
  let μ := (volume : Measure (ℝ × ℝ)).restrict
    (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
  let P := fun l => referenceLatticeChiralPhase B (k l)
  let F := fun l y => (P l y * conj (P j y)) * A y
  let c := fun l => (w x : ℂ)⁻¹ * g l * conj (P l x) / V
  have hP (l : ι) : Continuous (P l) := by unfold P referenceLatticeChiralPhase momentumPairing; fun_prop
  have hp (l : ι) (y : ℝ × ℝ) : ‖P l y‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hI (l : ι) : Integrable (F l) μ := hA.bdd_mul (c := 1)
    (((hP l).mul (hP j).star).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by simp [hp])
  have he (y : ℝ × ℝ) : conj (P j y) * ((w x : ℂ)⁻¹ * G (y - x) * A y) =
      ∑ l, c l * F l y := by
    dsimp only [G]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [F, c, P, ← referenceLatticeChiralPhase_conj, referenceLatticeChiralPhase_sub,
      div_eq_mul_inv]
    ring
  change _ = ∫ y, conj (P j y) * ((w x : ℂ)⁻¹ * G (y - x) * A y) ∂μ
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun l _ => (hI l).const_mul _)]
  simp only [referenceLatticeChiralFourierFactorRight, PiLp.toLp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_const_mul, ← referenceLatticeChiralFieldMoment_eq_difference B hB A]
  simp only [referenceLatticeChiralFieldMoment, ← referenceLatticeChiralPhase_conj]
  change (w x : ℂ)⁻¹ * ((g l * ((∫ y, F l y ∂μ) / V)) * conj (P l x)) =
    c l * ∫ y, F l y ∂μ
  dsimp [c]
  ring

end TiltedIsing.Impl.RG
