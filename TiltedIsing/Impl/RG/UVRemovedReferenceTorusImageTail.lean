-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImages
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # The nonzero images of a reference shell

On a close lift, one half of the available
decay provides the finite-size gain and the other half sums the
image lattice. The statement applies equally to differentiated shells.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- On lifts within one half of the minimum period, deleting the central
image costs a stretched exponential in the scaled period. The amplitude
`A` is the planar shell's decay prefactor. -/
theorem referenceTorus_image_tail_bound
    {E : Type*} [NormedAddCommGroup E]
    (a b cstar : ℝ) (ha : 0 < a) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (period : ℤ × ℤ → E) (L s A : ℝ), 0 < L → 0 < s → 0 ≤ A → cstar ≤ L * s →
      (∀ z : ℤ × ℤ, b * L * momentumNorm (z.1, z.2) ≤ ‖period z‖) →
      ∀ x : E, ‖x‖ ≤ b * L / 2 →
      ∀ (phase : ℤ × ℤ → ℂ) (f : E → ℂ),
        (∀ z, ‖phase z‖ = 1) →
        (∀ y, ‖f y‖ ≤ A * Real.exp (-a * Real.sqrt (s * ‖y‖))) →
        Summable (fun z : {z : ℤ × ℤ // z ≠ 0} => phase z * f (x + period z)) ∧
        ‖∑' z : {z : ℤ × ℤ // z ≠ 0}, phase z * f (x + period z)‖ ≤
          C * A * Real.exp (-c * Real.sqrt (s * L)) := by
  let σ := b * cstar / 2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨K, hK, hsums⟩ := infrared_exp_sqrt_lattice_sum (a / 2) σ (by positivity) hσ
  obtain ⟨hsum, hmass⟩ := hsums σ hσ le_rfl
  refine ⟨K / σ ^ 2, a / 2 * Real.sqrt (b / 2), by positivity, by positivity, ?_⟩
  intro period L s A hL hs hA hstop hperiod x hx phase f hphase hf
  let e := Real.exp (-(a / 2 * Real.sqrt (b / 2)) * Real.sqrt (s * L))
  let g := fun z : ℤ × ℤ => Real.exp (-(a / 2) * Real.sqrt (σ * momentumNorm (z.1, z.2)))
  have hdom (z : {z : ℤ × ℤ // z ≠ 0}) : ‖phase z * f (x + period z)‖ ≤ A * e * g z := by
    have hi : (1 : ℝ) ≤ momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) := by
      have hcoords : z.val.1 ≠ 0 ∨ z.val.2 ≠ 0 := by
        by_contra! hz
        exact z.property (Prod.ext hz.1 hz.2)
      apply Real.le_sqrt_of_sq_le
      rcases hcoords with h | h
      · have hh : (1 : ℝ) ≤ |(z.val.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith [sq_abs (z.val.1 : ℝ)]
      · have hh : (1 : ℝ) ≤ |(z.val.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith [sq_abs (z.val.2 : ℝ)]
    have htri : ‖period z‖ ≤ ‖x + period z‖ + ‖x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (x + period z) x
    have hBL : b * L ≤ b * L * momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hi
    have hd : b * L * momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) / 2 ≤
        ‖x + period z‖ := by linarith [hperiod z.val]
    have hbase : Real.sqrt (b / 2) * Real.sqrt (s * L) ≤ Real.sqrt (s * ‖x + period z‖) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ b / 2)]
      apply Real.sqrt_le_sqrt
      calc
        _ = s * (b * L / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hs.le
    have hindex : Real.sqrt (σ * momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ))) ≤
        Real.sqrt (s * ‖x + period z‖) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (b * (L * s) / 2) * momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [σ]; gcongr) (momentumNorm_nonneg _)
        _ = s * (b * L * momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd hs.le
    have he : Real.exp (-a * Real.sqrt (s * ‖x + period z‖)) ≤ e * g z := by
      dsimp [e, g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hbase ha.le, mul_le_mul_of_nonneg_left hindex ha.le]
    rw [norm_mul, hphase, one_mul]
    exact (hf _).trans ((mul_le_mul_of_nonneg_left he hA).trans_eq (by ring))
  have hsub : Summable (fun z : {z : ℤ × ℤ // z ≠ 0} => g z) :=
    hsum.comp_injective Subtype.val_injective
  have hmajor := hsub.mul_left (A * e)
  have habs : Summable (fun z : {z : ℤ × ℤ // z ≠ 0} => ‖phase z * f (x + period z)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have htotal : (∑' z : {z : ℤ × ℤ // z ≠ 0}, g z) ≤ K / σ ^ 2 :=
    (hsum.tsum_subtype_le g _ (fun _ => Real.exp_nonneg _)).trans hmass
  refine ⟨habs.of_norm, (norm_tsum_le_tsum_norm habs).trans ?_⟩
  calc
    _ ≤ ∑' z : {z : ℤ × ℤ // z ≠ 0}, A * e * g z := habs.tsum_le_tsum hdom hmajor
    _ = A * e * ∑' z : {z : ℤ × ℤ // z ≠ 0}, g z := tsum_mul_left
    _ ≤ A * e * (K / σ ^ 2) := mul_le_mul_of_nonneg_left htotal (by dsimp [e]; positivity)
    _ = _ := by dsimp [e]; ring

/-- Comparison of the antiperiodic image series to the central planar
shell in the negative Fourier phase, whose central term is evaluated
at `-x`. -/
theorem referenceTorus_shell_image_sub_planar_bound (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℝ) (hL : 0 < L) (h : ℤ)
      (chirality : Bool) (x : ℝ × ℝ), cstar ≤ L * (2 : ℝ) ^ h → ‖x‖ ≤ L / 4 →
      ‖referenceDensityTorusShellImageKernel L hL h chirality x -
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality) (-x)‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * L)) := by
  obtain ⟨C₀, a, hC₀, ha, hdecay⟩ := referenceDensityShellProfilePropagator_inverse_fourier_decay
  obtain ⟨C, c, hC, hc, htail⟩ := referenceTorus_image_tail_bound
    (E := ℝ × ℝ) a (1 / 2) cstar ha (by norm_num) hcstar
  refine ⟨C * C₀, c, by positivity, hc, ?_⟩
  intro L hL h chirality x hstop hx
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let v := fun z : ℤ × ℤ => (L * (z.1 : ℝ), L * (z.2 : ℝ))
  let f := shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
  have hperiod (z : ℤ × ℤ) :
      (1 / 2 : ℝ) * L * momentumNorm (z.1, z.2) ≤ ‖v z‖ := by
    let zr : ℝ × ℝ := (z.1, z.2)
    have hzr : v z = L • zr := by ext <;> rfl
    have hroot : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have ht := (momentumNorm_le_sqrt_two_mul_productNorm zr).trans
      (mul_le_mul_of_nonneg_right hroot (norm_nonneg zr))
    rw [hzr, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    change (1 / 2 : ℝ) * L * momentumNorm zr ≤ L * ‖zr‖
    nlinarith [mul_le_mul_of_nonneg_left ht hL.le]
  have hphase (z : ℤ × ℤ) : ‖referenceDensityTorusImageSign z‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  have hf (y : ℝ × ℝ) : ‖f y‖ ≤ C₀ * s * Real.exp (-a * Real.sqrt (s * ‖y‖)) := by
    refine (hdecay h chirality y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le y) hs.le))
      (neg_nonpos.mpr ha.le)
  have hlocal : ‖-x‖ ≤ (1 / 2 : ℝ) * L / 2 := by rw [norm_neg]; linarith
  have hb := (htail v L s (C₀ * s) hL hs (by positivity) hstop hperiod (-x) hlocal _ f hphase hf).2
  have hsplit :
      referenceDensityTorusShellImageKernel L hL h chirality x =
        f (-x) + ∑' z : {z : ℤ × ℤ // z ≠ 0}, referenceDensityTorusImageSign z * f (-x + v z) := by
    have hsum := referenceDensityShellImageSeries_reflected_summable L hL h chirality x
    have hh := hsum.sum_add_tsum_subtype_compl ({0} : Finset (ℤ × ℤ))
    let e : {z : ℤ × ℤ // z ∉ ({0} : Finset (ℤ × ℤ))} ≃ {z : ℤ × ℤ // z ≠ 0} :=
      { toFun := fun z => ⟨z, fun hz => z.property (Finset.mem_singleton.mpr hz)⟩
        invFun := fun z => ⟨z, fun hz => z.property (Finset.mem_singleton.mp hz)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := e.tsum_eq (fun z : {z : ℤ × ℤ // z ≠ 0} =>
      referenceDensityTorusImageSign z * f (-x + v z))
    change (∑' z : {z : ℤ × ℤ // z ∉ ({0} : Finset (ℤ × ℤ))},
      referenceDensityTorusImageSign z * f (-x + v z)) = _ at he
    have hzero : referenceDensityTorusImageSign 0 * f (-x + v 0) = f (-x) := by
      simp [v, referenceDensityTorusImageSign, show ((0, 0) : ℝ × ℝ) = 0 by rfl]
    change (∑ z ∈ ({0} : Finset (ℤ × ℤ)), referenceDensityTorusImageSign z * f (-x + v z)) +
      (∑' z : {z : ℤ × ℤ // z ∉ ({0} : Finset (ℤ × ℤ))},
        referenceDensityTorusImageSign z * f (-x + v z)) = _ at hh
    rw [Finset.sum_singleton, hzero, he] at hh
    unfold referenceDensityTorusShellImageKernel
    exact hh.symm
  rw [hsplit, add_sub_cancel_left]
  exact hb.trans_eq (by dsimp [s]; ring)

end TiltedIsing.Impl.RG
