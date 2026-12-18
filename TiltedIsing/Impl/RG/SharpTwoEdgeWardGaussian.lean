-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-! # The Gaussian reference potential of the source

§5.7.2 [`sec:height-covariance`] ("Compare directly with the signed plane shells of the integrated reference action of `lem:gaussian-uv-input`"); fixes it as `v₀(y) = π⁻¹ e^{-|y|²}` (manuscript §5.7.2 [`sec:height-covariance`]).
This file

* defines `gmt20GaussianPotential` and computes its Fourier transform
 `v̂₀(p) = e^{-|p|²/4}` in the convention of `adaptedPotentialFourier`;
* builds the parameter record `GMT20WardTorusParameters.gaussian` with this potential
 (smooth, radial, exponentially decaying, normalized: all proved);
* proves `hv`: for every parameter record whose potential is `v₀` and every `L ≠ 0`, the
 sampled potential `t ↦ v̂₀(2πt/L)` is absolutely summable over `ℤ²`
 (`gmt20WardPotentialSample_summable_of_gaussian`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real ContDiff

namespace TiltedIsing.Impl.RG

/-- The source's reference potential `v₀(y) = π⁻¹ e^{-|y|²}` in adapted coordinates. -/
noncomputable def gmt20GaussianPotential (x : ℝ × ℝ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2))

/-- One-dimensional factor of the Fourier transform of `v₀`. -/
private theorem gaussian_fourier_one (t : ℝ) :
    ∫ x : ℝ, cexp (-I * ((t * x : ℝ) : ℂ)) * cexp (-((x : ℂ) ^ 2)) =
      (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(t : ℂ) ^ 2 / 4) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (-(t : ℂ))
  simp only [neg_mul, one_mul, div_one, mul_one, neg_sq] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ofReal_mul]
  ring_nf

/-- **Fourier transform of the Gaussian potential**: `v̂₀(p) = e^{-|p|²/4}`. -/
theorem gmt20GaussianPotential_fourier (p : ℝ × ℝ) :
    ∫ x : ℝ × ℝ, cexp (-I * (momentumPairing p x : ℂ)) * (gmt20GaussianPotential x : ℂ) =
      cexp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 4) := by
  let f : ℝ → ℂ := fun x => cexp (-I * ((p.1 * x : ℝ) : ℂ)) * cexp (-((x : ℂ) ^ 2))
  let g : ℝ → ℂ := fun x => cexp (-I * ((p.2 * x : ℝ) : ℂ)) * cexp (-((x : ℂ) ^ 2))
  have hfg : (fun x : ℝ × ℝ => cexp (-I * (momentumPairing p x : ℂ)) *
      (gmt20GaussianPotential x : ℂ)) = fun x => (π : ℂ)⁻¹ * (f x.1 * g x.2) := by
    funext x
    simp only [f, g, gmt20GaussianPotential, momentumPairing, ofReal_mul, ofReal_add,
      ofReal_inv, ofReal_exp, ofReal_neg, ofReal_pow]
    rw [show -I * ((p.1 : ℂ) * x.1 + p.2 * x.2) = -I * (p.1 * x.1) + -I * (p.2 * x.2) by ring,
      show -((x.1 : ℂ) ^ 2 + (x.2 : ℂ) ^ 2) = -((x.1 : ℂ) ^ 2) + -((x.2 : ℂ) ^ 2) by ring,
      Complex.exp_add, Complex.exp_add]
    ring
  rw [hfg, integral_const_mul]
  have hprod : ∫ x : ℝ × ℝ, f x.1 * g x.2 = (∫ x, f x) * ∫ y, g y :=
    integral_prod_mul (μ := volume) (ν := volume) f g
  rw [hprod]
  simp only [f, g, gaussian_fourier_one]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhalf : (π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ) = π := by
    rw [← cpow_add _ _ hπ]
    norm_num
  calc (π : ℂ)⁻¹ * ((π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(p.1 : ℂ) ^ 2 / 4) *
        ((π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(p.2 : ℂ) ^ 2 / 4)))
      = (π : ℂ)⁻¹ * ((π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ)) *
          (cexp (-(p.1 : ℂ) ^ 2 / 4) * cexp (-(p.2 : ℂ) ^ 2 / 4)) := by ring
    _ = _ := by
      rw [hhalf, inv_mul_cancel₀ hπ, one_mul, ← Complex.exp_add]
      congr 1
      ring

theorem gmt20GaussianPotential_integral : (∫ x, gmt20GaussianPotential x) = 1 := by
  have h := gmt20GaussianPotential_fourier 0
  simp only [momentumPairing, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
    ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem gmt20GaussianPotential_contDiff : ContDiff ℝ ∞ gmt20GaussianPotential := by
  unfold gmt20GaussianPotential
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg)

theorem gmt20GaussianPotential_radial (x y : ℝ × ℝ) (h : momentumNorm x = momentumNorm y) :
    gmt20GaussianPotential x = gmt20GaussianPotential y := by
  unfold momentumNorm at h
  rw [Real.sqrt_inj (by positivity) (by positivity)] at h
  simp only [gmt20GaussianPotential, h]

theorem gmt20GaussianPotential_decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x,
    |gmt20GaussianPotential x| ≤ C * Real.exp (-c * momentumNorm x) := by
  refine ⟨Real.pi⁻¹ * Real.exp 1, 1, by positivity, one_pos, fun x => ?_⟩
  have hs : momentumNorm x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ momentumNorm x := Real.sqrt_nonneg _
  unfold gmt20GaussianPotential
  rw [abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp, ← hs]
  nlinarith [sq_nonneg (momentumNorm x - 1 / 2)]

/-- The reference parameter record with the source's Gaussian potential. -/
noncomputable def GMT20WardTorusParameters.gaussian
    (chart : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hchart : LinearMap.det chart.toLinearEquiv.toLinearMap = 1)
    (Δ Z : {x : ℝ // 0 < x}) (g : ℝ) : GMT20WardTorusParameters where
  momentumChart := chart
  momentumChart_det_one := hchart
  discriminant := Δ
  wavefunction := Z
  bareQuartic := g
  adaptedPotential := gmt20GaussianPotential
  adaptedPotential_smooth := gmt20GaussianPotential_contDiff
  adaptedPotential_radial := gmt20GaussianPotential_radial
  adaptedPotential_decay := gmt20GaussianPotential_decay
  adaptedPotential_normalized := gmt20GaussianPotential_integral

/-- The Fourier potential of a record with the source's Gaussian potential. -/
theorem GMT20WardTorusParameters.adaptedPotentialFourier_of_gaussian
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (p : ℝ × ℝ) :
    P.adaptedPotentialFourier p = ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) : ℂ) := by
  unfold GMT20WardTorusParameters.adaptedPotentialFourier
  rw [hP, gmt20GaussianPotential_fourier]
  push_cast
  ring_nf

/-- `exp(-a n²)` is summable over `ℤ` for `a > 0`. -/
theorem summable_int_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2) := by
  have hr : Real.exp (-a) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith : -a < 0)).trans_eq Real.exp_zero
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-a)).le hr
  have hnat : Summable fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeo
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- **`hv` for the source's Gaussian potential.** For every record whose potential is
`v₀ = π⁻¹ e^{-|y|²}` and every `L ≠ 0`, the sampled potential is absolutely summable
over `ℤ²`. -/
theorem gmt20WardPotentialSample_summable_of_gaussian (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) (L : ℝ) (hL : L ≠ 0) :
    Summable fun t : ℤ × ℤ => ‖gmt20WardPotentialSample P L t‖ := by
  set a : ℝ := (2 * Real.pi / L) ^ 2 / 4
  have ha : 0 < a := by
    have : 0 < (2 * Real.pi / L) ^ 2 := by
      have : 2 * Real.pi / L ≠ 0 := div_ne_zero (by positivity) hL
      positivity
    positivity
  have h1 := summable_int_exp_neg_mul_sq ha
  have h2 : Summable fun t : ℤ × ℤ =>
      Real.exp (-a * (t.1 : ℝ) ^ 2) * Real.exp (-a * (t.2 : ℝ) ^ 2) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine h2.congr fun t => ?_
  rw [gmt20WardPotentialSample, P.adaptedPotentialFourier_of_gaussian hP, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a]
  ring

/-- `hv` at the Gaussian record. -/
theorem gmt20WardPotentialSample_summable_gaussian
    (chart : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hchart : LinearMap.det chart.toLinearEquiv.toLinearMap = 1)
    (Δ Z : {x : ℝ // 0 < x}) (g L : ℝ) (hL : L ≠ 0) :
    Summable fun t : ℤ × ℤ =>
      ‖gmt20WardPotentialSample (GMT20WardTorusParameters.gaussian chart hchart Δ Z g) L t‖ :=
  gmt20WardPotentialSample_summable_of_gaussian _ rfl L hL

end TiltedIsing.Impl.RG

/-!
## Statement

### `gmt20WardPotentialSample_summable_of_gaussian`

```lean
theorem gmt20WardPotentialSample_summable_of_gaussian (P: GMT20WardTorusParameters)
 (hP: P.adaptedPotential = gmt20GaussianPotential) (L: ℝ) (hL: L ≠ 0):
 Summable fun t: ℤ × ℤ => ‖gmt20WardPotentialSample P L t‖
```

- Discharges the hypothesis `hv` of `gmt20WardTransferCoefficient_sub_chain_tendsto_zero`
 and `referenceMixedDensityCutoffTransfer_tendsto_ward` for the source's potential.
- `hP` is not an added premise: it restricts the general record `GMT20WardTorusParameters`
 (any smooth radial exponentially decaying normalized potential) to the source's choice
 (§5.7.2 [`sec:height-covariance`]: `v₀(y) = π⁻¹ e^{-|y|²}`). The record
 `GMT20WardTorusParameters.gaussian` shows the restriction is inhabited for every chart,
 `Δ, Z > 0` and coupling `g`.
- Proof: `v̂₀(p) = e^{-|p|²/4}` (`gmt20GaussianPotential_fourier`, from Mathlib's
 `fourierIntegral_gaussian` and Fubini), so the sample at `2πt/L` is
 `e^{-a t₁²} e^{-a t₂²}` with `a = π²/L²`, a product of summable sequences.
-/
