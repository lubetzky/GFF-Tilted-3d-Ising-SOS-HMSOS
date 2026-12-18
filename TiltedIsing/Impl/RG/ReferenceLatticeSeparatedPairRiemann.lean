-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
import Mathlib.Tactic

/-! # Gaussian-dominated Riemann sums on moving lattices

The directional equal-chirality symbol can be discontinuous at zero.
A physical step function on the deformed grid converges almost everywhere,
with a single Gaussian envelope for every matrix in a bounded family.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG

private theorem stepCorner_sub_le {h : ℝ} (hh : 0 < h) (a : ℝ) :
    |h * (⌊a / h⌋ : ℝ) - a| ≤ h := by
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (a / h)) hh.le
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (a / h)) hh
  rw [mul_div_cancel₀ _ hh.ne'] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Riemann sums of a Gaussian-dominated function continuous away from zero
converge along deformations with unit absolute determinant and common bounds
on their action and inverse action. -/
theorem referenceLatticePuncturedRiemannSum_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (h : ι → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (M : ι → Matrix (Fin 2) (Fin 2) ℝ) (E : ℝ) (hE : 0 < E)
    (hM : ∀ᶠ i in l, |(M i).det| = 1 ∧ ∀ x : ℝ × ℝ,
      momentumNorm (referenceLatticeMatrixApply (M i) x) ≤ E * momentumNorm x ∧
      momentumNorm (referenceLatticeMatrixApply (M i)⁻¹ x) ≤ E * momentumNorm x)
    (G : ℝ × ℝ → ℂ) (hG : ∀ p ≠ 0, ContinuousAt G p) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p, ‖G p‖ ≤ C * Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))) :
    Tendsto (fun i => (h i : ℂ) ^ 2 * ∑' k : ℤ × ℤ,
        G (referenceLatticeMatrixApply (M i) (h i * k.1, h i * k.2)))
      l (𝓝 (∫ p, G p)) := by
  let A i := referenceLatticeMatrixApply (M i)
  let B i := referenceLatticeMatrixApply (M i)⁻¹
  let corner (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    (s * (⌊p.1 / s⌋ : ℝ), s * (⌊p.2 / s⌋ : ℝ))
  let P i p := A i (corner (h i) (B i p))
  have hh' : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh.eventually (Ioo_mem_nhdsGT one_pos)
  have hz : ∀ᶠ i in l, (M i).det ≠ 0 := hM.mono fun i hi => by
    intro hz
    simp [hz] at hi
  have hAB (i : ι) (hi : (M i).det ≠ 0) (p : ℝ × ℝ) : A i (B i p) = p := by
    simp only [A, B, referenceLatticeMatrixApply_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), referenceLatticeMatrixApply_one]
  have hBA (i : ι) (hi : (M i).det ≠ 0) (p : ℝ × ℝ) : B i (A i p) = p := by
    simp only [A, B, referenceLatticeMatrixApply_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi), referenceLatticeMatrixApply_one]
  let L := E * Real.sqrt 2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hdist : ∀ᶠ i in l, ∀ p, ‖P i p - p‖ ≤ L * h i := by
    filter_upwards [hM, hz, hh'] with i hi hdet hhi p
    let F := referenceLatticeMatrixContinuousLinearEquiv (M i) hdet
    have hcorner : ‖corner (h i) (B i p) - B i p‖ ≤ h i := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by simpa [corner, Real.norm_eq_abs] using stepCorner_sub_le hhi.1 (B i p).1,
        by simpa [corner, Real.norm_eq_abs] using stepCorner_sub_le hhi.1 (B i p).2⟩
    have hdiff : P i p - p = A i (corner (h i) (B i p) - B i p) := by
      change F (corner (h i) (B i p)) - p = F _
      rw [map_sub]
      exact congrArg (F (corner (h i) (B i p)) - ·) (hAB i hdet p).symm
    rw [hdiff]
    calc
      _ ≤ momentumNorm (A i (corner (h i) (B i p) - B i p)) := momentumProductNorm_le _
      _ ≤ E * momentumNorm (corner (h i) (B i p) - B i p) := (hi.2 _).1
      _ ≤ E * (Real.sqrt 2 * ‖corner (h i) (B i p) - B i p‖) :=
        mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hE.le
      _ ≤ L * h i := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hcorner hL.le
  let D (p : ℝ × ℝ) := (C * Real.exp (2 * c * L ^ 2)) *
    (Real.exp (-(c / 2) * p.1 ^ 2) * Real.exp (-(c / 2) * p.2 ^ 2))
  have hD : Integrable D volume := by
    have he := integrable_exp_neg_mul_sq (b := c / 2) (by positivity)
    exact ((he.mul_prod he).const_mul _ : _)
  have hdom : ∀ᶠ i in l, ∀ᵐ p ∂volume, ‖G (P i p)‖ ≤ D p := by
    filter_upwards [hdist, hh'] with i hi hhi
    apply Eventually.of_forall
    intro p
    have hclose : ‖P i p - p‖ ≤ L :=
      (hi p).trans (mul_le_of_le_one_right hL.le hhi.2.le)
    have hs (a b : ℝ) (hab : |b - a| ≤ L) : -c * b ^ 2 ≤ -(c / 2) * a ^ 2 + c * L ^ 2 := by
      have hd := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hd
      have ha : a ^ 2 ≤ 2 * b ^ 2 + 2 * L ^ 2 := by
        nlinarith [sq_nonneg (2 * b - a)]
      nlinarith [mul_le_mul_of_nonneg_left ha hc.le]
    have h₀ := hs p.1 (P i p).1 (by
      exact (le_max_left _ _ : |(P i p).1 - p.1| ≤ _).trans hclose)
    have h₁ := hs p.2 (P i p).2 (by
      exact (le_max_right _ _ : |(P i p).2 - p.2| ≤ _).trans hclose)
    refine (hbound _).trans ?_
    dsimp only [D]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
  have hmeas (i : ι) : AEStronglyMeasurable (fun p => G (P i p)) volume := by
    have hm (q : ℝ × ℝ → ℝ) (hq : Continuous q) :
        Measurable (fun p => ⌊q p / h i⌋) :=
      (hq.measurable.div_const _).floor
    let b (j : ℤ × ℤ) := G (A i (h i * j.1, h i * j.2))
    have hb₁ : Continuous (fun p => (B i p).1) := by
      dsimp [B, referenceLatticeMatrixApply]; fun_prop
    have hb₂ : Continuous (fun p => (B i p).2) := by
      dsimp [B, referenceLatticeMatrixApply]; fun_prop
    exact ((measurable_of_countable b).comp
      ((hm _ hb₁).prodMk (hm _ hb₂))).aestronglyMeasurable
  have hlim : ∀ᵐ p ∂volume, Tendsto (fun i => G (P i p)) l (𝓝 (G p)) := by
    filter_upwards [(volume : Measure (ℝ × ℝ)).ae_ne 0] with p hp
    apply (hG p hp).tendsto.comp
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hdist.mono fun i hi => hi p)
    simpa only [mul_zero] using (hh.mono_right nhdsWithin_le_nhds).const_mul L
  have hmain := tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall hmeas) hdom hD hlim
  refine hmain.congr' ?_
  filter_upwards [hM, hz, hh'] with i hi hdet hhi
  let F p := G (A i p)
  have hF p : ‖F p‖ ≤ C * Real.exp (-(c / E ^ 2) * (p.1 ^ 2 + p.2 ^ 2)) := by
    have he := (hi.2 (A i p)).2
    change momentumNorm (B i (A i p)) ≤ _ at he
    rw [hBA i hdet] at he
    have he₂ := pow_le_pow_left₀ (momentumNorm_nonneg _) he 2
    rw [mul_pow, momentumNorm, Real.sq_sqrt (by positivity),
      momentumNorm, Real.sq_sqrt (by positivity)] at he₂
    refine (hbound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    have he₃ : (p.1 ^ 2 + p.2 ^ 2) / E ^ 2 ≤ (A i p).1 ^ 2 + (A i p).2 ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hE)).mpr (by simpa only [mul_comm] using he₂)
    calc
      _ ≤ -c * ((p.1 ^ 2 + p.2 ^ 2) / E ^ 2) :=
        mul_le_mul_of_nonpos_left he₃ (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  have he : (fun p => G (P i (A i p))) = latticeStep F (h i) := by
    funext p
    change G (A i (corner (h i) (B i (A i p)))) = _
    rw [hBA i hdet]
    rfl
  have hint := referenceLatticeMatrixApply_integral (M i) hdet (fun p => G (P i p))
  change (∫ p, G (P i (A i p))) = _ at hint
  rw [he, abs_inv, hi.1, inv_one, one_smul] at hint
  rw [← hint, integral_latticeStep F C (c / E ^ 2) (by positivity) hF hhi.1]

end TiltedIsing.Impl.RG
