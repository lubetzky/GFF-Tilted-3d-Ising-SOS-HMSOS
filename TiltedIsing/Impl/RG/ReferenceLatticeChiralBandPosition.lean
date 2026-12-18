-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeUVCellCoordinates
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace
import Mathlib.Tactic

/-! # Spatial formulas for the high bands -/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The high-band kernel, with each shell in physical position coordinates. -/
noncomputable def referenceLatticeChiralBandKernel
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (M : ℤ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc (M + 1) (N : ℤ), referenceLatticeTorusShellImageKernel χ B h ω x

/-- The antiperiodic phase with the sign used in the shell image formula. -/
noncomputable def referenceLatticeChiralPhase
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))

/-- In position arguments (y-x), a shell Fourier phase splits into a
positive-frequency phase at (x) and a negative-frequency phase at (y). -/
theorem referenceLatticeChiralPhase_sub
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    referenceLatticeChiralPhase B k (y - x) =
      referenceLatticeChiralPhase B (referenceLatticeInversion k) x *
        referenceLatticeChiralPhase B k y := by
  unfold referenceLatticeChiralPhase
  rw [referenceLatticeModeMomentum_inversion, ← Complex.exp_add]
  congr 1
  simp only [momentumPairing, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- Summing the finite Poisson identities gives the retained Fourier expansion
for the full high band, with one inverse area. -/
theorem referenceLatticeChiralBandKernel_eq_fourier
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (M : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeChiralBandKernel χ B N M ω x =
      (∑ i, referenceLatticeMixedCutoffPropagator χ B M N ω
          (referenceLatticeModeEnumeration χ B hB N i).1 *
        referenceLatticeChiralPhase B (referenceLatticeModeEnumeration χ B hB N i).1 x) /
        (referenceLatticeVolume B : ℂ) := by
  classical
  unfold referenceLatticeChiralBandKernel
  have hs (h : ℤ) (hh : h ∈ Finset.Icc (M + 1) (N : ℤ)) :
      referenceLatticeTorusShellImageKernel χ B h ω x =
        (∑ i, referenceLatticeTorusShellPropagator χ B h ω
            (referenceLatticeModeEnumeration χ B hB N i).1 *
          referenceLatticeChiralPhase B (referenceLatticeModeEnumeration χ B hB N i).1 x) /
          (referenceLatticeVolume B : ℂ) := by
    have hp := referenceLattice_shell_finite_poisson_normalized χ B hB N h
      (Finset.mem_Icc.mp hh).2 ω x
    rw [← hp]
    congr 1
    rw [(referenceLatticeModeEnumeration χ B hB N).sum_comp
      (fun k => referenceLatticeTorusShellPropagator χ B h ω k.1 *
        referenceLatticeChiralPhase B k.1 x)]
    exact Finset.sum_subtype
      (F := referenceLatticeRetainedModeFintype χ B hB N)
      (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
      (fun _ => (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset)
      (fun k => referenceLatticeTorusShellPropagator χ B h ω k *
        referenceLatticeChiralPhase B k x)
  rw [Finset.sum_congr rfl hs, ← Finset.sum_div, Finset.sum_comm]
  simp only [referenceLatticeMixedCutoffPropagator, Finset.sum_mul]

/-- The normalized periodic Fourier moment of a spatial field, using the
difference of two antiperiodic phases. -/
noncomputable def referenceLatticeChiralFieldMoment
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (A : (ℝ × ℝ) → ℂ) (k l : ℤ × ℤ) : ℂ :=
  (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
    (referenceLatticeChiralPhase B k x *
      referenceLatticeChiralPhase B (referenceLatticeInversion l) x) * A x) /
    (referenceLatticeVolume B : ℂ)

/-- The difference of two half-shifted labels fixes the field moment. -/
theorem referenceLatticeChiralFieldMoment_eq_difference
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (A : (ℝ × ℝ) → ℂ) (k l : ℤ × ℤ) :
    referenceLatticeChiralFieldMoment B hB A k l =
      referenceLatticeChiralFieldMoment B hB A (k - l) 0 := by
  unfold referenceLatticeChiralFieldMoment
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  simp only [referenceLatticeChiralPhase, ← Complex.exp_add, referenceLatticeModeMomentum_inversion]
  congr 1
  simp only [referenceLatticeModeMomentum, momentumPairing, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, referenceLatticeMatrixApply,
    referenceDensityModeCoordinate, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  push_cast
  ring

private theorem chiralPhase_norm (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ)
    (x : ℝ × ℝ) : ‖referenceLatticeChiralPhase B k x‖ = 1 := by
  simp [referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]

private theorem chiralPhase_continuous (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    Continuous (referenceLatticeChiralPhase B k) := by
  unfold referenceLatticeChiralPhase momentumPairing
  fun_prop

/-- The signed pair trace is the spatial integral of two high
kernels evaluated at opposite differences, times the localized fields. -/
theorem referenceLatticeChiralBandMatrix_trace_mul_eq_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M M' : ℤ)
    (A A' : (ℝ × ℝ) → ℂ)
    (hA : IntegrableOn A (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)))
    (hA' : IntegrableOn A' (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))) :
    (referenceLatticeChiralBandMatrix χ B hB N ω M
        (fun p => referenceLatticeChiralFieldMoment B hB A p 0) *
      referenceLatticeChiralBandMatrix χ B hB N ω M'
        (fun p => referenceLatticeChiralFieldMoment B hB A' p 0)).trace =
    ∫ z, (referenceLatticeChiralBandKernel χ B N M ω (z.2 - z.1) * A z.2) *
      (referenceLatticeChiralBandKernel χ B N M' ω (z.1 - z.2) * A' z.1) ∂
      ((volume.restrict (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))).prod
        (volume.restrict (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)))) := by
  classical
  let μ : Measure (ℝ × ℝ) := volume.restrict
    (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
  let e := referenceLatticeModeEnumeration χ B hB N
  let g := fun i => referenceLatticeMixedCutoffPropagator χ B M N ω (e i).1
  let g' := fun i => referenceLatticeMixedCutoffPropagator χ B M' N ω (e i).1
  let v : ℂ := referenceLatticeVolume B
  let F := fun (U : (ℝ × ℝ) → ℂ) i j x =>
    (referenceLatticeChiralPhase B (e i).1 x *
      referenceLatticeChiralPhase B (referenceLatticeInversion (e j).1) x) * U x
  have hF (U : (ℝ × ℝ) → ℂ) (hU : Integrable U μ) (i j) :
      Integrable (F U i j) μ :=
    hU.bdd_mul ((chiralPhase_continuous B (e i).1).mul
      (chiralPhase_continuous B (referenceLatticeInversion (e j).1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [norm_mul, chiralPhase_norm, chiralPhase_norm, mul_one])
  have hexpand (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      (referenceLatticeChiralBandKernel χ B N M ω (z.2 - z.1) * A z.2) *
        (referenceLatticeChiralBandKernel χ B N M' ω (z.1 - z.2) * A' z.1) =
      ∑ i, ∑ j, (g i * g' j / v ^ 2) * (F A' j i z.1 * F A i j z.2) := by
    rw [referenceLatticeChiralBandKernel_eq_fourier χ B hB N,
      referenceLatticeChiralBandKernel_eq_fourier χ B hB N]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g, g', e, F, v, referenceLatticeChiralPhase_sub, ← inv_pow]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, referenceLatticeChiralBandMatrix]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_prod_mul, ← referenceLatticeChiralFieldMoment_eq_difference
        B hB A (e i).1 (e j).1, ← referenceLatticeChiralFieldMoment_eq_difference
        B hB A' (e j).1 (e i).1]
      change (g i * ((∫ x, F A i j x ∂μ) / v)) *
        (g' j * ((∫ x, F A' j i x ∂μ) / v)) = _
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    · intro j _
      exact ((hF A' hA' j i).mul_prod (hF A hA i j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      ((hF A' hA' j i).mul_prod (hF A hA i j)).const_mul _

end TiltedIsing.Impl.RG
