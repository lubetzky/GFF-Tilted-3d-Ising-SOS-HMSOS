-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardMixedUV
public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianOuter
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Uniform large-volume Fourier limit of the Gaussian Ward symbol

Expand the resolvent into wider Gaussian Fourier terms. Each width obeys
Poisson summation on the actual lattice and the width-one term dominates
all widths in absolute Fourier mass.
-/

public section

open Classical Filter Topology MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The planar kernel of the normalized Fourier transform of the width-`u` Gaussian. -/
@[expose] noncomputable def referenceLatticeWardPlanarGaussian (u : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((u ^ 2)⁻¹ * Real.pi⁻¹ * Real.exp (-((u⁻¹ • x).1 ^ 2 + (u⁻¹ • x).2 ^ 2)) : ℝ)

/-- The normalized width-`u` Fourier sum on the actual periodic grid. -/
@[expose] noncomputable def referenceLatticeWardGaussianGrid
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (u : ℝ) : ℂ :=
  let p := referenceLatticePeriodicMomentum B
  (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
    (Real.exp (-(u ^ 2 * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4) : ℂ) *
      referenceLatticeWardFourierCharacter B x k

private theorem referenceLatticeWardGaussianGrid_norm_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ‖referenceLatticeWardGaussianGrid B x u‖ ≤ ‖referenceLatticeWardGaussianGrid B 0 1‖ := by
  let p := referenceLatticePeriodicMomentum B
  let F := fun k => Real.exp (-((p k).1 ^ 2 + (p k).2 ^ 2) / 4)
  have hF : Summable F := by
    convert referenceLatticeGaussianSample_summable B hB using 1
    ext k
    simp only [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), momentumNorm, p, F]
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  unfold referenceLatticeWardGaussianGrid
  dsimp only
  simp only [norm_mul, one_pow, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hz (k : ℤ × ℤ) : referenceLatticeWardFourierCharacter B 0 k = 1 := by
    simp [referenceLatticeWardFourierCharacter, momentumPairing]
  have hnorm (k : ℤ × ℤ) : ‖referenceLatticeWardFourierCharacter B x k‖ = 1 := by
    simp [referenceLatticeWardFourierCharacter, Complex.norm_exp]
  simp_rw [hz, mul_one]
  change _ ≤ ‖∑' k, (F k : ℂ)‖
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
  refine tsum_of_norm_bounded hF.hasSum fun k => ?_
  rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ u ^ 2 by nlinarith)
    (show 0 ≤ (p k).1 ^ 2 + (p k).2 ^ 2 by positivity)
  change -(u ^ 2 * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4 ≤ _
  nlinarith

private theorem referenceLatticeWardSymbol_series (d a : ℂ) (hda : ‖d * a‖ < 1) (p : ℝ × ℝ) :
    HasSum (fun j : ℕ => (d ^ 2 * a * ((d * a) ^ 2) ^ j) *
      (Real.exp (-((2 * (j : ℝ) + 1) * (p.1 ^ 2 + p.2 ^ 2)) / 4) : ℂ))
      (gmt20WardSymbol d a p) := by
  let f : ℝ := Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)
  have hf : ‖(f : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hq : ‖(d * (a * (f : ℂ))) ^ 2‖ < 1 := by
    rw [norm_pow, ← mul_assoc, norm_mul]
    exact pow_lt_one₀ (by positivity)
      ((mul_le_of_le_one_right (norm_nonneg _) hf).trans_lt hda) (by norm_num)
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (d ^ 2 * a * (f : ℂ))
  have hv : d ^ 2 * a * (f : ℂ) * (1 - (d * (a * (f : ℂ))) ^ 2)⁻¹ =
      gmt20WardSymbol d a p := by
    unfold gmt20WardSymbol
    rw [neg_sq, div_eq_mul_inv]
    congr 1
    ring
  rw [hv] at h
  refine h.congr_fun fun j => ?_
  have he : (Real.exp (-((2 * (j : ℝ) + 1) * (p.1 ^ 2 + p.2 ^ 2)) / 4) : ℂ) =
      (f : ℂ) ^ (2 * j + 1) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_inj, show f = _ from rfl, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, pow_add, pow_one, pow_mul, ← mul_assoc d a (f : ℂ), mul_pow, mul_pow]
  ring

private theorem referenceLattice_summable_prod_norm {I J : Type*}
    (f : I → ℂ) (w : J → ℂ) (hf : Summable (fun i => ‖f i‖))
    (hw : Summable (fun j => ‖w j‖)) :
    Summable (fun z : I × J => ‖f z.1‖ * ‖w z.2‖) := by
  apply (summable_prod_of_nonneg
    (f := fun z : I × J => ‖f z.1‖ * ‖w z.2‖)
    (fun z => mul_nonneg (norm_nonneg (f z.1)) (norm_nonneg (w z.2)))).2
  constructor
  · intro i
    exact hw.mul_left ‖f i‖
  · simp_rw [tsum_mul_left]
    exact hf.mul_right (∑' j, ‖w j‖)

/-- The Gaussian expansion of the regular Ward multiplier can be summed inside
or outside the torus Fourier sum. -/
theorem referenceLatticeWardSymbol_grid_eq_gaussianSeries
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ)
    (d a : ℂ) (hda : ‖d * a‖ < 1) :
    (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
        gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k) =
      ∑' j : ℕ, (d ^ 2 * a * ((d * a) ^ 2) ^ j) *
        referenceLatticeWardGaussianGrid B x (Real.sqrt (2 * (j : ℝ) + 1)) := by
  let f := fun k => referenceLatticeGaussianSample B k
  let w := fun j : ℕ => d ^ 2 * a * ((d * a) ^ 2) ^ j
  let c := referenceLatticeWardFourierCharacter B x
  let p := referenceLatticePeriodicMomentum B
  let G (j : ℕ) (k : ℤ × ℤ) : ℂ :=
    Real.exp (-((2 * (j : ℝ) + 1) * ((p k).1 ^ 2 + (p k).2 ^ 2)) / 4)
  have hw : Summable fun j => ‖w j‖ := by
    have hq : ‖d * a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hda (by decide)
    simpa only [w, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (sq_nonneg ‖d * a‖) hq).mul_left (‖d‖ ^ 2 * ‖a‖)
  have hf := referenceLatticeGaussianSample_summable B hB
  have hG (j : ℕ) (k : ℤ × ℤ) : ‖G j k‖ ≤ ‖f k‖ := by
    simp only [G, f, p, referenceLatticeGaussianSample, momentumNorm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply Real.exp_le_exp.mpr
    have hn : 1 ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ (p k).1 ^ 2 + (p k).2 ^ 2 by positivity)
    nlinarith
  have hm : Summable (fun z : (ℤ × ℤ) × ℕ => ‖f z.1‖ * ‖w z.2‖) :=
    referenceLattice_summable_prod_norm f w hf hw
  have hsum : Summable (fun z : (ℤ × ℤ) × ℕ => c z.1 * (w z.2 * G z.2 z.1)) := by
    refine Summable.of_norm_bounded hm fun z => ?_
    have hc : ‖c z.1‖ = 1 := by simp [c, referenceLatticeWardFourierCharacter, Complex.norm_exp]
    rw [norm_mul, hc, one_mul, norm_mul, mul_comm ‖f z.1‖]
    exact mul_le_mul_of_nonneg_left (hG _ _) (norm_nonneg _)
  have hs (k : ℤ × ℤ) : c k * gmt20WardSymbol d a (p k) =
      ∑' j, c k * (w j * G j k) :=
    ((referenceLatticeWardSymbol_series d a hda (p k)).mul_left (c k)).tsum_eq.symm
  change (referenceLatticeVolume B : ℂ)⁻¹ * (∑' k, c k * gmt20WardSymbol d a (p k)) =
    ∑' j, w j * referenceLatticeWardGaussianGrid B x (Real.sqrt (2 * (j : ℝ) + 1))
  simp_rw [hs]
  rw [hsum.prod_symm.tsum_comm, ← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [referenceLatticeWardGaussianGrid]
  rw [Real.sq_sqrt (by positivity), ← tsum_mul_left]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp only [G, c, p]
  ring

/-- Uniform on the compact shape family, the regular Ward Fourier sum
converges to the planar sum of Gaussian kernels. -/
theorem referenceLatticeWardSymbol_grid_tendsto_gaussianSeries
    {ι : Type*} {l : Filter ι} (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (t : ι → ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) (hS : ∀ᶠ i in l, S i ∈ K)
    (ht : Tendsto t l atTop) (x : ℝ × ℝ) (d a : ℂ) (hda : ‖d * a‖ < 1) :
    Tendsto (fun i =>
      let B := t i • S i
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ, referenceLatticeWardFourierCharacter B x k *
        gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)) l
      (𝓝 (∑' j : ℕ, (d ^ 2 * a * ((d * a) ^ 2) ^ j) *
        referenceLatticeWardPlanarGaussian (Real.sqrt (2 * (j : ℝ) + 1)) x)) := by
  let B i := t i • S i
  let w j := d ^ 2 * a * ((d * a) ^ 2) ^ j
  let u j := Real.sqrt (2 * (j : ℝ) + 1)
  have hw : Summable fun j => ‖w j‖ := by
    have hq : ‖d * a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hda (by decide)
    simpa only [w, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (sq_nonneg ‖d * a‖) hq).mul_left (‖d‖ ^ 2 * ‖a‖)
  have hB : ∀ᶠ i in l, (B i).det ≠ 0 := by
    filter_upwards [hS, ht.eventually_ge_atTop 1] with i hi hti
    simp only [B, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (one_pos.trans_le hti).ne') (hdet _ hi)
  have hgrid (y : ℝ × ℝ) (v : ℝ) (hv : 0 < v) :
      Tendsto (fun i => referenceLatticeWardGaussianGrid (B i) y v) l
        (𝓝 (referenceLatticeWardPlanarGaussian v y)) :=
    referenceLatticeGaussianFourierSum_tendsto S t K hK hdet hS ht y v hv
  let C := ‖referenceLatticeWardPlanarGaussian 1 0‖ + 1
  have hC : ∀ᶠ i in l, ‖referenceLatticeWardGaussianGrid (B i) 0 1‖ ≤ C :=
    ((hgrid 0 1 one_pos).norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      (fun _ h => le_of_lt h)
  have hu (j : ℕ) : 1 ≤ u j := by
    dsimp only [u]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun i j => w j * referenceLatticeWardGaussianGrid (B i) x (u j))
    (hw.mul_right C)
    (fun j => (hgrid x (u j) (one_pos.trans_le (hu j))).const_mul (w j))
    (by
      filter_upwards [hB, hC] with i hi hci j
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((referenceLatticeWardGaussianGrid_norm_le (B i) hi x (hu j)).trans hci) (norm_nonneg _))
  refine h.congr' ?_
  filter_upwards [hB] with i hi
  exact (referenceLatticeWardSymbol_grid_eq_gaussianSeries (B i) hi x d a hda).symm

/-- The planar kernel is the inverse Fourier integral with normalization `(2π)⁻²`. -/
theorem referenceLatticeWardPlanarGaussian_eq_integral (u : ℝ) (hu : 0 < u) (x : ℝ × ℝ) :
    referenceLatticeWardPlanarGaussian u x =
      (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
        ∫ p : ℝ × ℝ, (Real.exp (-(u ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / 4) : ℂ) *
          Complex.exp (Complex.I * (momentumPairing p x : ℂ)) := by
  let b : ℝ := u ^ 2 / 4
  let F (x t : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
    Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hB : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF : (fun p : ℝ × ℝ => (Real.exp (-(u ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / 4) : ℂ) *
        Complex.exp (Complex.I * (momentumPairing p x : ℂ))) =
      fun p => F x.1 p.1 * F x.2 p.2 := by
    funext p
    simp only [F, b, Complex.ofReal_exp, ← Complex.exp_add, momentumPairing]
    congr 1
    push_cast
    ring
  have hI (y : ℝ) : (∫ t : ℝ, F y t) =
      ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(y : ℂ) ^ 2 / (4 * (b : ℂ))) :=
    fourierIntegral_gaussian (by simpa only [Complex.ofReal_re] using hb) _
  have hroot : (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ)) *
      (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ)) = (Real.pi : ℂ) / (b : ℂ) := by
    rw [← Complex.cpow_add _ _ (div_ne_zero hπ hB), show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
      Complex.cpow_one]
  rw [hF, Measure.volume_eq_prod, integral_prod_mul, hI, hI, mul_mul_mul_comm, hroot, ← Complex.exp_add]
  unfold referenceLatticeWardPlanarGaussian
  push_cast
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have he : -((u : ℂ)⁻¹ * (x.1 : ℂ)) ^ 2 - ((u : ℂ)⁻¹ * (x.2 : ℂ)) ^ 2 =
      -(x.1 : ℂ) ^ 2 / (4 * (b : ℂ)) + -(x.2 : ℂ) ^ 2 / (4 * (b : ℂ)) := by
    dsimp only [b]
    push_cast
    field_simp
    <;> ring
  rw [← he]
  dsimp only [b]
  push_cast
  field_simp
  <;> ring

/-- On the small-coupling disc, the planar Gaussian series is the inverse
Fourier integral of the regular Ward multiplier. -/
theorem referenceLatticeWardSymbol_gaussianSeries_eq_integral
    (d a : ℂ) (hda : ‖d * a‖ < 1) (x : ℝ × ℝ) :
    (∑' j : ℕ, (d ^ 2 * a * ((d * a) ^ 2) ^ j) *
      referenceLatticeWardPlanarGaussian (Real.sqrt (2 * (j : ℝ) + 1)) x) =
      (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
        ∫ p : ℝ × ℝ, gmt20WardSymbol d a p * Complex.exp (Complex.I * (momentumPairing p x : ℂ)) := by
  let w j := d ^ 2 * a * ((d * a) ^ 2) ^ j
  let e (p : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing p x : ℂ))
  let G (j : ℕ) (p : ℝ × ℝ) : ℂ :=
    (Real.exp (-((2 * (j : ℝ) + 1) * (p.1 ^ 2 + p.2 ^ 2)) / 4) : ℂ) * e p
  let H (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)
  have hH : Integrable H := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Measure.volume_eq_prod]
    refine (h.mul_prod h).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [H]
    rw [← Real.exp_add]
    congr 1
    ring
  have hg (j : ℕ) (p : ℝ × ℝ) : ‖G j p‖ ≤ H p := by
    have he : ‖e p‖ = 1 := by simp [e, Complex.norm_exp]
    simp only [G, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), H]
    apply Real.exp_le_exp.mpr
    have hn : 1 ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ p.1 ^ 2 + p.2 ^ 2 by positivity)]
  have hi (j : ℕ) : Integrable (fun p => w j * G j p) := by
    apply (hH.const_mul ‖w j‖).mono'
    · have hC : Continuous (fun p => w j * G j p) := by
        unfold G e momentumPairing
        fun_prop
      exact hC.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hg j p) (norm_nonneg _)
  have hw : Summable fun j => ‖w j‖ := by
    have hq : ‖d * a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hda (by decide)
    simpa only [w, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (sq_nonneg ‖d * a‖) hq).mul_left (‖d‖ ^ 2 * ‖a‖)
  have hs : Summable fun j => ∫ p, ‖w j * G j p‖ := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (hw.mul_right (∫ p, H p))
    intro j
    rw [← integral_const_mul]
    exact integral_mono (hi j).norm (hH.const_mul _)
      (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg j p) (norm_nonneg _))
  have heq (p : ℝ × ℝ) : gmt20WardSymbol d a p * e p = ∑' j, w j * G j p := by
    have h := ((referenceLatticeWardSymbol_series d a hda p).mul_right (e p)).tsum_eq.symm
    simpa only [G, w, mul_assoc] using h
  change _ = _ * ∫ p, gmt20WardSymbol d a p * e p
  simp_rw [heq]
  rw [← integral_tsum_of_summable_integral_norm hi hs, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have h : 0 < 2 * (j : ℝ) + 1 := by positivity
  rw [referenceLatticeWardPlanarGaussian_eq_integral _ (Real.sqrt_pos.mpr h) x,
    Real.sq_sqrt h.le, integral_const_mul]
  dsimp only [G, e, w]
  ring

end TiltedIsing.Impl.RG
