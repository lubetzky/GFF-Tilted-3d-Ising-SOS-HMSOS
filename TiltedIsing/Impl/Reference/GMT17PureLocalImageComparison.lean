-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The image-propagator comparison: finite torus versus plane

Sub-step (4) of the construction lemma, the finite-size comparison of the
propagators (the image-propagator estimate of GMT20 App. B, arXiv:1902.09920, there with a
stretched-exponential rate from Gevrey regularity; here with the polynomial rate that the
`(1+|y₁|)^{-2}(1+|y₂|)^{-2}` decay of `planarShell_decay` gives). By the image identity (E1) the
finite-torus propagator minus the planar one is the sum over the nonzero images; on the
fundamental domain `|x₁|, |x₂| ≤ L/2` each nonzero image is at distance at least `L|k_i|/2`, so
the tail is `O(L^{-2})` (with `Σ_{k ≠ 0} k^{-2} = π²/3`, `hasSum_zeta_two`).

## Statement

* `imageTail_le` (PROVEN): `|y| ≤ L/2`, `L > 0` ⇒ `Σ_{k ≠ 0} w(y - Lk) ≤ 16/L²`.
* `norm_imageSeries_sub_le` (PROVEN): if `‖G y‖ ≤ C w(y₁) w(y₂)` (`C ≥ 0`), then on the
 fundamental domain `‖Σ_k imageSign k · G(x - Lk) - G x‖ ≤ C (32/L²)(1 + 16/L²)`.
* `norm_positionPropagator_zero_sub_planar_le` (PROVEN, premise `c₀ > 0` only): one constant
 `C'` such that for all `L ≥ 1`, both chiralities and `|x₁|, |x₂| ≤ L/2`,
 `‖G^{(0)}_L(x) - Ĝ^{(0)}(x)‖ ≤ C'/L²`, `G^{(0)}_L = positionPropagator c0 L 0 0 w`,
 `Ĝ^{(0)} = RG.shellInverseFourierInterpolation (shellMultiplier c0 0 0 w)`.
 Quantifier order: `∃ C', ∀ L w x`; `C'` depends on `P, c₀` only.
-/

@[expose] public section

open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- `Σ_{k ∈ ℤ} k^{-2} = π²/3 ≤ 4` (the term `k = 0` is `0` in Lean's convention). -/
theorem summable_inv_int_sq : Summable (fun k : ℤ => 1 / ((k : ℝ) ^ 2)) :=
  Real.summable_one_div_int_pow.mpr (by norm_num)

theorem tsum_inv_int_sq_le : ∑' k : ℤ, 1 / ((k : ℝ) ^ 2) ≤ 4 := by
  have h1 := hasSum_zeta_two
  have h3 : HasSum (fun n : ℕ => (1 : ℝ) / (((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2)
      (Real.pi ^ 2 / 6 - 0) := by
    have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1
    convert h2 using 1
    · funext n; push_cast; ring
    · simp
  have h4 : HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℤ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6) := by
    convert h1 using 1
  have h5 := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => (1 : ℝ) / ((k : ℝ)) ^ 2) h4 h3
  rw [h5.tsum_eq]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

/-- The image tail `Σ_{k ≠ 0} w(y - Lk)`. -/
noncomputable def imageTail (L y : ℝ) : ℝ :=
  ∑' k : ℤ, if k = 0 then 0 else latticeWeight (y - L * k)

theorem latticeWeight_image_le {L y : ℝ} (hL : 0 < L) (hy : |y| ≤ L / 2) {k : ℤ} (hk : k ≠ 0) :
    latticeWeight (y - L * k) ≤ 4 / L ^ 2 * (1 / ((k : ℝ) ^ 2)) := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hlow : L * |(k : ℝ)| / 2 ≤ |y - L * k| := by
    have h1 : L * |(k : ℝ)| ≤ |y - L * k| + |y| := by
      calc L * |(k : ℝ)| = |L * k| := by rw [abs_mul, abs_of_pos hL]
        _ = |-(y - L * k) + y| := by ring_nf
        _ ≤ |-(y - L * k)| + |y| := abs_add_le _ _
        _ = |y - L * k| + |y| := by rw [abs_neg]
    nlinarith
  have hpos : 0 < L * |(k : ℝ)| / 2 := by positivity
  have heq : 4 / L ^ 2 * (1 / ((k : ℝ) ^ 2)) = ((L * |(k : ℝ)| / 2) ^ 2)⁻¹ := by
    rw [div_pow, mul_pow, sq_abs]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
    ring
  rw [heq]
  unfold latticeWeight
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ hpos.le (by linarith [abs_nonneg (y - L * k)]) 2

theorem imageTail_terms_le {L y : ℝ} (hL : 0 < L) (hy : |y| ≤ L / 2) (k : ℤ) :
    (if k = 0 then 0 else latticeWeight (y - L * k)) ≤ 4 / L ^ 2 * (1 / ((k : ℝ) ^ 2)) := by
  split_ifs with hk
  · positivity
  · exact latticeWeight_image_le hL hy hk

theorem summable_imageTail_terms {L : ℝ} (hL : 0 < L) (y : ℝ) :
    Summable (fun k : ℤ => if k = 0 then 0 else latticeWeight (y - L * k)) := by
  refine (summable_imageRow_terms hL y).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · split_ifs
    · exact le_rfl
    · exact latticeWeight_nonneg _
  · split_ifs
    · exact latticeWeight_nonneg _
    · exact le_rfl

/-- **The image tail on the fundamental domain** (PROVEN): `Σ_{k ≠ 0} w(y - Lk) ≤ 16/L²`. -/
theorem imageTail_le {L y : ℝ} (hL : 0 < L) (hy : |y| ≤ L / 2) : imageTail L y ≤ 16 / L ^ 2 := by
  unfold imageTail
  calc _ ≤ ∑' k : ℤ, 4 / L ^ 2 * (1 / ((k : ℝ) ^ 2)) :=
        (summable_imageTail_terms hL y).tsum_le_tsum (imageTail_terms_le hL hy)
          (summable_inv_int_sq.mul_left _)
    _ = 4 / L ^ 2 * ∑' k : ℤ, 1 / ((k : ℝ) ^ 2) := tsum_mul_left
    _ ≤ 4 / L ^ 2 * 4 := mul_le_mul_of_nonneg_left tsum_inv_int_sq_le (by positivity)
    _ = 16 / L ^ 2 := by ring

theorem imageTail_nonneg (L y : ℝ) : 0 ≤ imageTail L y := by
  unfold imageTail
  exact tsum_nonneg fun k => by split_ifs; exacts [le_rfl, latticeWeight_nonneg _]

/-- The image row is the direct term plus the tail. -/
theorem imageRow_eq_add_imageTail {L : ℝ} (hL : 0 < L) (y : ℝ) :
    imageRow L y = latticeWeight y + imageTail L y := by
  unfold imageRow imageTail
  rw [(summable_imageRow_terms hL y).tsum_eq_add_tsum_ite 0]
  simp

/-- **The image comparison** (PROVEN): on the fundamental domain the image series differs from
its direct term by `O(L^{-2})`. -/
theorem norm_imageSeries_sub_le {G : ℝ × ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ y, ‖G y‖ ≤ C * (latticeWeight y.1 * latticeWeight y.2)) {L : ℝ} (hL : 0 < L)
    (x : ℝ × ℝ) (hx1 : |x.1| ≤ L / 2) (hx2 : |x.2| ≤ L / 2) :
    ‖(∑' k : ℤ × ℤ, imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))) - G x‖ ≤
      C * (32 / L ^ 2 * (1 + 16 / L ^ 2)) := by
  classical
  set f : ℤ × ℤ → ℂ := fun k => imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))
  set a : ℤ → ℝ := fun k => latticeWeight (x.1 - L * k)
  set b : ℤ → ℝ := fun k => latticeWeight (x.2 - L * k)
  set a' : ℤ → ℝ := fun k => if k = 0 then 0 else a k
  set b' : ℤ → ℝ := fun k => if k = 0 then 0 else b k
  have ha : Summable a := summable_imageRow_terms hL x.1
  have hb : Summable b := summable_imageRow_terms hL x.2
  have ha' : Summable a' := summable_imageTail_terms hL x.1
  have hb' : Summable b' := summable_imageTail_terms hL x.2
  have ha0 : ∀ k, 0 ≤ a k := fun _ => latticeWeight_nonneg _
  have hb0 : ∀ k, 0 ≤ b k := fun _ => latticeWeight_nonneg _
  have ha'0 : ∀ k, 0 ≤ a' k := fun k => by simp only [a']; split_ifs; exacts [le_rfl, ha0 k]
  have hb'0 : ∀ k, 0 ≤ b' k := fun k => by simp only [b']; split_ifs; exacts [le_rfl, hb0 k]
  have hab : Summable (fun k : ℤ × ℤ => a k.1 * b k.2) := ha.mul_of_nonneg hb ha0 hb0
  have hdom : ∀ k, ‖f k‖ ≤ C * (a k.1 * b k.2) := by
    intro k
    simp only [f, a, b]
    rw [norm_mul, norm_imageSign, one_mul]
    exact hG _
  have hf : Summable f := ((hab.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hdom).of_norm
  have hx0 : x - (L * (((0 : ℤ × ℤ).1 : ℤ) : ℝ), L * (((0 : ℤ × ℤ).2 : ℤ) : ℝ)) = x := by
    ext <;> simp
  have hf0 : f 0 = G x := by
    simp only [f]
    rw [hx0]
    simp [imageSign]
  rw [hf.tsum_eq_add_tsum_ite 0, hf0, add_sub_cancel_left]
  set g : ℤ × ℤ → ℂ := fun k => if k = 0 then 0 else f k
  have h1 : Summable (fun k : ℤ × ℤ => a' k.1 * b k.2) := ha'.mul_of_nonneg hb ha'0 hb0
  have h2 : Summable (fun k : ℤ × ℤ => a k.1 * b' k.2) := ha.mul_of_nonneg hb' ha0 hb'0
  have hdom' : ∀ k, ‖g k‖ ≤ C * (a' k.1 * b k.2 + a k.1 * b' k.2) := by
    intro k
    simp only [g]
    split_ifs with hk
    · rw [norm_zero]
      exact mul_nonneg hC (add_nonneg (mul_nonneg (ha'0 _) (hb0 _)) (mul_nonneg (ha0 _) (hb'0 _)))
    · refine (hdom k).trans (mul_le_mul_of_nonneg_left ?_ hC)
      by_cases h₁ : k.1 = 0
      · have h₂ : k.2 ≠ 0 := fun h₂ => hk (Prod.ext h₁ h₂)
        have e1 : a' k.1 = 0 := by simp [a', h₁]
        have e2 : b' k.2 = b k.2 := by simp [b', h₂]
        rw [e1, e2, zero_mul, zero_add]
      · have e1 : a' k.1 = a k.1 := by simp [a', h₁]
        rw [e1]
        have := mul_nonneg (ha0 k.1) (hb'0 k.2)
        linarith
  have hsum12 : Summable (fun k : ℤ × ℤ => C * (a' k.1 * b k.2 + a k.1 * b' k.2)) :=
    (h1.add h2).mul_left C
  have hgn : Summable (fun k => ‖g k‖) := hsum12.of_nonneg_of_le (fun _ => norm_nonneg _) hdom'
  have hT1 := imageTail_le hL hx1
  have hT2 := imageTail_le hL hx2
  have hR1 : imageRow L x.1 ≤ 1 + 16 / L ^ 2 := by
    rw [imageRow_eq_add_imageTail hL]; linarith [latticeWeight_le_one x.1]
  have hR2 : imageRow L x.2 ≤ 1 + 16 / L ^ 2 := by
    rw [imageRow_eq_add_imageTail hL]; linarith [latticeWeight_le_one x.2]
  have hT10 := imageTail_nonneg L x.1
  have hT20 := imageTail_nonneg L x.2
  calc ‖∑' k, g k‖ ≤ ∑' k, ‖g k‖ := norm_tsum_le_tsum_norm hgn
    _ ≤ ∑' k : ℤ × ℤ, C * (a' k.1 * b k.2 + a k.1 * b' k.2) := hgn.tsum_le_tsum hdom' hsum12
    _ = C * (imageTail L x.1 * imageRow L x.2 + imageRow L x.1 * imageTail L x.2) := by
        rw [tsum_mul_left, h1.tsum_add h2, ← ha'.tsum_mul_tsum hb h1, ← ha.tsum_mul_tsum hb' h2]
        rfl
    _ ≤ C * (16 / L ^ 2 * (1 + 16 / L ^ 2) + (1 + 16 / L ^ 2) * (16 / L ^ 2)) := by
        have e1 : imageTail L x.1 * imageRow L x.2 ≤ 16 / L ^ 2 * (1 + 16 / L ^ 2) :=
          mul_le_mul hT1 hR2 (imageRow_nonneg _ _) (by positivity)
        have e2 : imageRow L x.1 * imageTail L x.2 ≤ (1 + 16 / L ^ 2) * (16 / L ^ 2) :=
          mul_le_mul hR1 hT2 hT20 (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) hC
    _ = C * (32 / L ^ 2 * (1 + 16 / L ^ 2)) := by ring

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- **The single-scale image-propagator comparison** (PROVEN, premise: smoothness of the
multiplier): `‖G^{(k,z)}_L(x) - Ĝ^{(k,z)}(x)‖ ≤ C'/L²` on the fundamental domain, uniformly in
`L ≥ 1` (the constant depends on `k`, `z`). -/
theorem norm_positionPropagator_sub_planar_le_of_contDiff (hc : 0 < c0) {k : ℕ} {z : ℂ}
    (hm : ∀ w, ContDiff ℝ ∞ (P.shellMultiplier c0 k z w)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ L : ℝ, 1 ≤ L → ∀ (w : ℤˣ) (x : ℝ × ℝ), |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖P.positionPropagator c0 L k z w x -
          shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) x‖ ≤ C' / L ^ 2 := by
  obtain ⟨C, hC, hG⟩ := P.planarShell_decay_uniform_of_contDiff c0 hc hm
  refine ⟨C * 32 * 17, by positivity, fun L hL w x hx1 hx2 => ?_⟩
  have hL0 : 0 < L := by linarith
  rw [P.positionPropagator_eq_image c0 hc hL0 k z w (hm w) x]
  refine (norm_imageSeries_sub_le hC (hG w) hL0 x hx1 hx2).trans ?_
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h16 : 16 / L ^ 2 ≤ 16 := div_le_self (by norm_num) hL2
  calc C * (32 / L ^ 2 * (1 + 16 / L ^ 2)) ≤ C * (32 / L ^ 2 * 17) := by gcongr; linarith
    _ = C * 32 * 17 / L ^ 2 := by ring

/-- **The first-shell image-propagator comparison** (PROVEN, premise `c₀ > 0` only). -/
theorem norm_positionPropagator_zero_sub_planar_le (hc : 0 < c0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ L : ℝ, 1 ≤ L → ∀ (w : ℤˣ) (x : ℝ × ℝ), |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖P.positionPropagator c0 L 0 0 w x -
          shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) x‖ ≤ C' / L ^ 2 :=
  P.norm_positionPropagator_sub_planar_le_of_contDiff c0 hc (P.contDiff_shellMultiplier_zero c0 hc)

end GMT20Parameters

end TiltedIsing.Impl.Reference
