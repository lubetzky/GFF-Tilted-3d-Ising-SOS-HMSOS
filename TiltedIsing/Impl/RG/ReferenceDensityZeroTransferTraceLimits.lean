-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusZeroMode
import TiltedIsing.Impl.RG.ReferenceDensityShells
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic

/-! # Size of the zero-transfer vacuum traces

Rescale the free fermion labels to the unit torus before bounding the traces.
The interaction factors contribute the inverse powers of the volume in these
rescaled coordinates. -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem abs_intCast_le_halfShift (n : ℤ) :
    |(n : ℝ)| ≤ 2 * |(n : ℝ) + 1 / 2| := by
  by_cases hn : 0 ≤ n
  · have h : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + 1 / 2)]
    linarith
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith : (n : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (n : ℝ) + 1 / 2 ≤ 0)]
    linarith

private theorem norm_label_le_unitDispersion (ω : Bool) (k : ℤ × ℤ) :
    ‖(finTwoArrowEquiv ℤ).symm k‖ ≤
      ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖ := by
  let d := referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)
  have h₁ : |(k.1 : ℝ)| ≤ |d.im| := by
    calc
      _ ≤ 2 * |(k.1 : ℝ) + 1 / 2| := abs_intCast_le_halfShift _
      _ ≤ |d.im| := by
        dsimp [d, referenceDensityDiracDispersion, referenceDensityTorusMomentum,
          referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.neg_re,
          zero_mul, mul_zero, zero_sub, add_zero, zero_add, sub_zero, neg_zero,
          one_mul, neg_one_mul, div_one, abs_neg, abs_mul]
        rw [abs_of_pos (by norm_num : 0 < (2 : ℝ)), abs_of_pos Real.pi_pos]
        nlinarith [abs_nonneg ((k.1 : ℝ) + 1 / 2), Real.pi_gt_three]
  have h₂ : |(k.2 : ℝ)| ≤ |d.re| := by
    calc
      _ ≤ 2 * |(k.2 : ℝ) + 1 / 2| := abs_intCast_le_halfShift _
      _ ≤ |d.re| := by
        cases ω <;>
          simp [d, referenceDensityDiracDispersion, referenceDensityTorusMomentum,
            referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, abs_mul,
            abs_of_pos Real.pi_pos] <;>
          nlinarith [abs_nonneg ((k.2 : ℝ) + 1 / 2), Real.pi_gt_three]
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  exact max_le (h₁.trans (Complex.abs_im_le_norm d)) (h₂.trans (Complex.abs_re_le_norm d))

/-- Absolute summability of the unit-side vacuum trace holds for every cycle
of length greater than two. -/
theorem referenceDensityUnitTrace_summable (ω : Bool) {r : ℕ} (hr : 2 < r) :
    Summable (fun k : ℤ × ℤ =>
      ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ r) := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow
    (show (2 : ℝ) < r by exact_mod_cast hr)
  have hs' := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr hs
  apply hs'.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with k hk
  have hn : 0 < ‖(finTwoArrowEquiv ℤ).symm k‖ :=
    norm_pos_iff.mpr (fun h => hk ((finTwoArrowEquiv ℤ).symm.injective (by simpa using h)))
  rw [Real.norm_of_nonneg (by positivity), Function.comp_apply, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast]
  simpa only [inv_pow] using inv_anti₀ (pow_pos hn r)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_label_le_unitDispersion ω k) r)

private theorem norm_cutoffDiv_le (L : ℝ) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    ‖(referenceDensityCutoffMultiplier L N k : ℂ) /
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖ ≤
      ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← one_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  unfold referenceDensityCutoffMultiplier
  have h := honeycombShellCutoff_mem_unitInterval
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k)
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The rescaled zero-transfer trace has an absolute bound independent
of the side length and ultraviolet cutoff. -/
theorem referenceDensityUnitTrace_norm_le (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) {r : ℕ} (hr : 2 < r) :
    ‖∑ k : ReferenceDensityRetainedMode L hL N,
      ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.val)) ^ r‖ ≤
      ∑' k : ℤ × ℤ,
        ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ r := by
  let A (k : ℤ × ℤ) := ‖referenceDensityDiracDispersion ω
    (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ r
  let f (k : ReferenceDensityRetainedMode L hL N) :=
    ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.val)) ^ r
  calc
    ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ k : ReferenceDensityRetainedMode L hL N, A k.val := by
      apply Finset.sum_le_sum
      intro k _
      dsimp only [A, f]
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_cutoffDiv_le L N ω k.val) r
    _ = ∑ k ∈ (Finset.univ : Finset (ReferenceDensityRetainedMode L hL N)).image
        (fun k => k.val), A k :=
      (Finset.sum_image (f := A) (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑' k, A k :=
      (referenceDensityUnitTrace_summable ω hr).sum_le_tsum _ (fun _ _ => by positivity)

/-- The vacuum weight of two length-r chiral traces connected solely by zero-transfer
interactions is uniformly O(1), with an explicit bound from unit-side trace norms. -/
theorem referenceDensityZeroTransferTrace_product_norm_le
    (L : ℝ) (hL : 0 < L) (N r : ℕ) (hr : 2 < r) (g v₀ : ℂ) :
    let A (ω : Bool) := ∑' k : ℤ × ℤ,
      ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ ^ r
    ‖(g * (L : ℂ)^2 * v₀)^r *
      referenceDensityZeroTransferTrace L hL N true r *
      referenceDensityZeroTransferTrace L hL N false r‖ ≤
      ‖g * v₀‖^r * A true * A false := by
  dsimp only
  rw [referenceDensityZeroTransferTrace_product, norm_mul, norm_mul, norm_pow]
  gcongr
  · exact referenceDensityUnitTrace_norm_le L hL N true hr
  · exact referenceDensityUnitTrace_norm_le L hL N false hr

/-- At any fixed volume the cutoff is eventually one at each fixed mode. -/
theorem referenceDensityCutoffMultiplier_eventually_one (L : ℝ) (k : ℤ × ℤ) :
    ∀ᶠ N : ℕ in atTop, referenceDensityCutoffMultiplier L N k = 1 := by
  let q := referenceDensityPhysicalModeMomentum L k
  have ht : Tendsto (fun N : ℕ => (2 : ℝ)^N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually_ge_atTop (momentumNorm q)] with N hN
  unfold referenceDensityCutoffMultiplier
  apply honeycombShellCutoff_one
  change momentumNorm (((2 : ℝ)^N)⁻¹ • q) ≤ 1
  change momentumNorm (((2 : ℝ)^N)⁻¹ * q.1, ((2 : ℝ)^N)⁻¹ * q.2) ≤ 1
  rw [momentumNorm_scale q _ (by positivity), ← div_eq_inv_mul]
  exact (div_le_one (by positivity)).mpr hN

/-- After rescaling to the unit side, the vacuum trace has the same ultraviolet
limit for every positive side length. -/
theorem referenceDensityUnitTrace_tendsto (L : ℝ) (hL : 0 < L)
    (ω : Bool) {r : ℕ} (hr : 2 < r) :
    Tendsto (fun N : ℕ => ∑ k : ReferenceDensityRetainedMode L hL N,
      ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.val)) ^ r)
      atTop (𝓝 (∑' k : ℤ × ℤ,
        (referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k))⁻¹ ^ r)) := by
  let f (N : ℕ) (k : ℤ × ℤ) :=
    ((referenceDensityCutoffMultiplier L N k : ℂ) /
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)) ^ r
  have hsum (N : ℕ) :
      (∑ k : ReferenceDensityRetainedMode L hL N, f N k.val) = ∑' k, f N k := by
    have heq : (∑ k : ReferenceDensityRetainedMode L hL N, f N k.val) =
        (∑' k : ReferenceDensityRetainedMode L hL N, f N k.val) := (tsum_fintype _).symm
    refine heq.trans (tsum_subtype_eq_of_support_subset (f := f N)
      (s := referenceDensityRetainedModeSet L N) (by
        intro k hk
        by_contra he
        have hz : referenceDensityCutoffMultiplier L N k = 0 := by
          simpa only [referenceDensityRetainedModeSet, Set.mem_setOf_eq, not_not] using he
        have hr' : r ≠ 0 := by omega
        simpa [f, hz, hr'] using hk))
  change Tendsto (fun N : ℕ => ∑ k : ReferenceDensityRetainedMode L hL N, f N k.val) _ _
  refine Tendsto.congr (fun N => (hsum N).symm) ?_
  apply tendsto_tsum_of_dominated_convergence (referenceDensityUnitTrace_summable ω hr)
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [referenceDensityCutoffMultiplier_eventually_one L k] with N hN
    simp [f, hN, one_div]
  · exact Filter.Eventually.of_forall fun N k => by
      dsimp only [f]
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_cutoffDiv_le L N ω k) r

/-- The exact ultraviolet limit of the two-trace zero-transfer vacuum weight.
Its expression is independent of the side length. -/
theorem referenceDensityZeroTransferTrace_product_tendsto
    (L : ℝ) (hL : 0 < L) (r : ℕ) (hr : 2 < r) (g v₀ : ℂ) :
    let T (ω : Bool) := ∑' k : ℤ × ℤ,
      (referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k))⁻¹ ^ r
    Tendsto (fun N : ℕ => (g * (L : ℂ)^2 * v₀)^r *
      referenceDensityZeroTransferTrace L hL N true r *
      referenceDensityZeroTransferTrace L hL N false r)
      atTop (𝓝 ((g * v₀)^r * T true * T false)) := by
  dsimp only
  simp_rw [referenceDensityZeroTransferTrace_product]
  exact ((referenceDensityUnitTrace_tendsto L hL true hr).const_mul _).mul
    (referenceDensityUnitTrace_tendsto L hL false hr)

/-- Quarter-turn symmetry kills a zero-transfer trace whenever the phase
to the corresponding power differs from one. In particular this removes
the one-current trace and the zero-transfer bubble at finite cutoff. -/
theorem referenceDensityZeroTransferTrace_eq_zero_of_phase_ne_one
    (L : ℝ) (hL : 0 < L) (N r : ℕ) (ω : Bool)
    (hr : (-(if ω then Complex.I else -Complex.I)) ^ r ≠ 1) :
    referenceDensityZeroTransferTrace L hL N ω r = 0 := by
  let c := -(if ω then Complex.I else -Complex.I)
  let f (k : ReferenceDensityRetainedMode L hL N) :=
    (((L : ℂ)^2)⁻¹ * referenceDensityRawPropagatorMultiplier L hL N ω k.val)^r
  have hf (k : ReferenceDensityRetainedMode L hL N) :
      f (referenceDensityRetainedQuarterTurn L hL N k) = c^r * f k := by
    change (((L : ℂ)^2)⁻¹ * referenceDensityRawPropagatorMultiplier L hL N ω
      (referenceDensityQuarterTurn k.val))^r = c^r * f k
    rw [referenceDensityRawPropagatorMultiplier_quarterTurn]
    change (_ * (c * _))^r = _
    rw [show ∀ a b : ℂ, a * (c * b) = c * (a * b) from fun a b => mul_left_comm a c b,
      mul_pow]
  have hsum := Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL N) f
  simp_rw [hf, ← Finset.mul_sum] at hsum
  change (∑ k, f k) = 0
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hr)
  rw [sub_mul, one_mul, hsum, sub_self]

end TiltedIsing.Impl.RG
