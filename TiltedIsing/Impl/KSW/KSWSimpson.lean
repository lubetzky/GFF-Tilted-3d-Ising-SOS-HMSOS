-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # Simpson's rule with error bound

KSW Lemma 6.1 (Hildebrand 1987, Miller 1960).  One-dimensional Simpson's rule with the bound
`|∫_{x-h}^{x+h} f - (h/3)(f(x-h)+4f(x)+f(x+h))| ≤ M h⁵/90` where `M` bounds the fourth derivative
(stated for a chain of derivatives `F i`, `F 0 = f`), then on lattice cells with SEPARATE fourth
derivative suprema in the two directions. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

theorem ksw_hasDerivAt_mono (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => c * t ^ (k + 1)) (c * ((k : ℝ) + 1) * t ^ k) t := by
  have := (hasDerivAt_pow (k + 1) t).const_mul c
  refine this.congr_deriv ?_
  simp only [Nat.add_sub_cancel]; push_cast; ring

/-- If `|ψ'| ≤ φ'` on `(0,h)` and `ψ(0) = φ(0) = 0`, then `|ψ| ≤ φ` on `[0,h]`. -/
theorem ksw_bound_of_deriv {ψ ψ' φ φ' : ℝ → ℝ} {h : ℝ}
    (hψc : ContinuousOn ψ (Icc 0 h)) (hφc : ContinuousOn φ (Icc 0 h))
    (hψ : ∀ t ∈ Ioo 0 h, HasDerivAt ψ (ψ' t) t)
    (hφ : ∀ t ∈ Ioo 0 h, HasDerivAt φ (φ' t) t)
    (hb : ∀ t ∈ Ioo 0 h, |ψ' t| ≤ φ' t) (hψ0 : ψ 0 = 0) (hφ0 : φ 0 = 0) :
    ∀ t ∈ Icc 0 h, |ψ t| ≤ φ t := by
  intro t ht
  have hint : interior (Icc (0 : ℝ) h) = Ioo 0 h := interior_Icc
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_refl 0, ht.1.trans ht.2⟩
  have m1 : MonotoneOn (fun s => φ s - ψ s) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h) (hφc.sub hψc)
    · rw [hint]; intro s hs
      exact ((hφ s hs).sub (hψ s hs)).differentiableAt.differentiableWithinAt
    · rw [hint]; intro s hs
      rw [((hφ s hs).sub (hψ s hs)).deriv]
      linarith [(abs_le.mp (hb s hs)).2]
  have m2 : MonotoneOn (fun s => φ s + ψ s) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h) (hφc.add hψc)
    · rw [hint]; intro s hs
      exact ((hφ s hs).add (hψ s hs)).differentiableAt.differentiableWithinAt
    · rw [hint]; intro s hs
      rw [((hφ s hs).add (hψ s hs)).deriv]
      linarith [(abs_le.mp (hb s hs)).1]
  have l1 := m1 h0 ht ht.1
  have l2 := m2 h0 ht ht.1
  simp only [hψ0, hφ0] at l1 l2
  rw [abs_le]
  constructor <;> linarith

/-- Simpson's rule, integral form, for a derivative chain `F 0, …, F 4` on `[x-h, x+h]`:
`|∫_{x-h}^{x+h} F 0 - (h/3)(F 0 (x-h) + 4 F 0 x + F 0 (x+h))| ≤ M h⁵ / 90`. -/
theorem ksw_simpson_integral (F : ℕ → ℝ → ℝ) {x h M : ℝ} (hh : 0 ≤ h)
    (hd : ∀ i < 4, ∀ s ∈ Icc (x - h) (x + h), HasDerivAt (F i) (F (i + 1) s) s)
    (hM : ∀ s ∈ Icc (x - h) (x + h), |F 4 s| ≤ M) :
    |(∫ s in (x - h)..(x + h), F 0 s) - h / 3 * (F 0 (x - h) + 4 * F 0 x + F 0 (x + h))|
      ≤ M * h ^ 5 / 90 := by
  set I := Icc (x - h) (x + h) with hI
  have hxp : ∀ t ∈ Icc (0 : ℝ) h, x + t ∈ I := fun t ht =>
    ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have hxm : ∀ t ∈ Icc (0 : ℝ) h, x - t ∈ I := fun t ht =>
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩
  have hxI : x ∈ I := ⟨by linarith, by linarith⟩
  have hcont : ∀ i ≤ 3, ContinuousOn (F i) I := fun i hi s hs =>
    (hd i (by omega) s hs).continuousAt.continuousWithinAt
  have hP : ∀ i < 4, ∀ t ∈ Icc (0 : ℝ) h,
      HasDerivAt (fun t => F i (x + t)) (F (i + 1) (x + t)) t := fun i hi t ht =>
    (hd i hi _ (hxp t ht)).comp_const_add x t
  have hQ : ∀ i < 4, ∀ t ∈ Icc (0 : ℝ) h,
      HasDerivAt (fun t => F i (x - t)) (-F (i + 1) (x - t)) t := fun i hi t ht =>
    (hd i hi _ (hxm t ht)).comp_const_sub x t
  have cP : ∀ i ≤ 3, ContinuousOn (fun t => F i (x + t)) (Icc 0 h) := fun i hi =>
    (hcont i hi).comp (continuous_const.add continuous_id).continuousOn hxp
  have cQ : ∀ i ≤ 3, ContinuousOn (fun t => F i (x - t)) (Icc 0 h) := fun i hi =>
    (hcont i hi).comp (continuous_const.sub continuous_id).continuousOn hxm
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) h, t ∈ Icc (0 : ℝ) h := fun t ht => ⟨ht.1.le, ht.2.le⟩
  -- third derivative
  set G3 : ℝ → ℝ := fun t => -(t / 3) * (F 3 (x + t) - F 3 (x - t)) with hG3
  set G2 : ℝ → ℝ := fun t => (1 / 3) * (F 1 (x + t) - F 1 (x - t))
      - t / 3 * (F 2 (x + t) + F 2 (x - t)) with hG2
  set G1 : ℝ → ℝ := fun t => (2 / 3) * (F 0 (x + t) + F 0 (x - t)) - (4 / 3) * F 0 x
      - t / 3 * (F 1 (x + t) - F 1 (x - t)) with hG1
  have hcG2 : ContinuousOn G2 (Icc 0 h) :=
    (((cP 1 (by norm_num)).sub (cQ 1 (by norm_num))).const_smul (1 / 3 : ℝ)).sub
      ((continuousOn_id.div_const 3).mul ((cP 2 (by norm_num)).add (cQ 2 (by norm_num))))
  have hcG1 : ContinuousOn G1 (Icc 0 h) :=
    ((((cP 0 (by norm_num)).add (cQ 0 (by norm_num))).const_smul (2 / 3 : ℝ)).sub
      continuousOn_const).sub
      ((continuousOn_id.div_const 3).mul ((cP 1 (by norm_num)).sub (cQ 1 (by norm_num))))
  have dG2 : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt G2 (G3 t) t := by
    intro t ht
    have e1 := ((hP 1 (by norm_num) t ht).sub (hQ 1 (by norm_num) t ht)).const_mul (1 / 3 : ℝ)
    have e2 := ((hasDerivAt_id' t).div_const 3).mul
      ((hP 2 (by norm_num) t ht).add (hQ 2 (by norm_num) t ht))
    refine (e1.sub e2).congr_deriv ?_
    simp only [hG3, Pi.add_apply, Pi.sub_apply]; ring
  have dG1 : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt G1 (G2 t) t := by
    intro t ht
    have e1 := ((hP 0 (by norm_num) t ht).add (hQ 0 (by norm_num) t ht)).const_mul (2 / 3 : ℝ)
    have e2 := ((hasDerivAt_id' t).div_const 3).mul
      ((hP 1 (by norm_num) t ht).sub (hQ 1 (by norm_num) t ht))
    refine ((e1.sub_const ((4 / 3 : ℝ) * F 0 x)).sub e2).congr_deriv ?_
    simp only [hG2, Pi.add_apply, Pi.sub_apply]; ring
  -- integral part
  have hint : ∀ u ∈ I, ∀ v ∈ I, IntervalIntegrable (F 0) volume u v := fun u hu v hv =>
    ((hcont 0 (by norm_num)).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hint0 : IntervalIntegrable (F 0) volume (x - h) (x + h) :=
    hint _ ⟨le_refl _, by linarith⟩ _ ⟨by linarith, le_refl _⟩
  have hprimD : ∀ u ∈ Ioo (x - h) (x + h),
      HasDerivAt (fun v => ∫ s in x..v, F 0 s) (F 0 u) u := by
    intro u hu
    have hu' : u ∈ I := Ioo_subset_Icc_self hu
    refine integral_hasDerivAt_right (hint x hxI u hu') ?_ ?_
    · exact ((hcont 0 (by norm_num)).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo u hu
    · exact (hd 0 (by norm_num) u hu').continuousAt
  have hprimC : ContinuousOn (fun v => ∫ s in x..v, F 0 s) I := by
    have := continuousOn_primitive_interval' hint0 (a := x) (b₁ := x - h) (b₂ := x + h)
      (by rw [uIcc_of_le (by linarith)]; exact hxI)
    rwa [uIcc_of_le (by linarith)] at this
  set g0 : ℝ → ℝ := fun t => (∫ s in x..(x + t), F 0 s) - (∫ s in x..(x - t), F 0 s)
      - t / 3 * (F 0 (x - t) + 4 * F 0 x + F 0 (x + t)) with hg0
  have hcg0 : ContinuousOn g0 (Icc 0 h) := by
    refine (((hprimC.comp (continuous_const.add continuous_id).continuousOn hxp).sub
      (hprimC.comp (continuous_const.sub continuous_id).continuousOn hxm))).sub
      ((continuousOn_id.div_const 3).mul (((cQ 0 (by norm_num)).add continuousOn_const).add
        (cP 0 (by norm_num))))
  have dg0 : ∀ t ∈ Ioo (0 : ℝ) h, HasDerivAt g0 (G1 t) t := by
    intro t ht
    have ht' := hIoo t ht
    have a1 : HasDerivAt (fun t => ∫ s in x..(x + t), F 0 s) (F 0 (x + t)) t := by
      have := (hprimD (x + t) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩).comp_const_add x t
      simpa using this
    have a2 : HasDerivAt (fun t => ∫ s in x..(x - t), F 0 s) (-F 0 (x - t)) t :=
      (hprimD (x - t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩).comp_const_sub x t
    have e2 := ((hasDerivAt_id' t).div_const 3).mul
      ((((hQ 0 (by norm_num) t ht').add_const (4 * F 0 x))).add (hP 0 (by norm_num) t ht'))
    refine ((a1.sub a2).sub e2).congr_deriv ?_
    simp only [hG1, Pi.add_apply, Pi.sub_apply]; ring
  -- bounds
  have b3 : ∀ t ∈ Ioo (0 : ℝ) h, |G3 t| ≤ 2 * M * t ^ 2 / 3 := by
    intro t ht
    have ht' := hIoo t ht
    have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F 3) (f' := F 4)
      (C := M) (s := I) (fun s hs => (hd 3 (by norm_num) s hs).hasDerivWithinAt)
      (fun s hs => by simpa using hM s hs) (convex_Icc _ _) (hxm t ht') (hxp t ht')
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at mv
    have e : x + t - (x - t) = 2 * t := by ring
    rw [e, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 2 * t)] at mv
    simp only [hG3]
    rw [abs_mul, abs_neg, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < t / 3)]
    have : 0 ≤ t / 3 := by linarith [ht.1]
    calc t / 3 * |F 3 (x + t) - F 3 (x - t)| ≤ t / 3 * (M * (2 * t)) :=
          mul_le_mul_of_nonneg_left mv this
      _ = 2 * M * t ^ 2 / 3 := by ring
  have s2 := ksw_bound_of_deriv (ψ := G2) (ψ' := G3) (φ := fun t => (2 * M / 9) * t ^ (2 + 1))
    (φ' := fun t => 2 * M * t ^ 2 / 3) (h := h) hcG2 (by fun_prop)
    (fun t ht => dG2 t (hIoo t ht))
    (fun t _ => (ksw_hasDerivAt_mono (2 * M / 9) 2 t).congr_deriv (by push_cast; ring))
    b3 (by simp [hG2]) (by simp)
  have s1 := ksw_bound_of_deriv (ψ := G1) (ψ' := G2) (φ := fun t => (M / 18) * t ^ (3 + 1))
    (φ' := fun t => (2 * M / 9) * t ^ (2 + 1)) (h := h) hcG1 (by fun_prop)
    (fun t ht => dG1 t (hIoo t ht))
    (fun t _ => (ksw_hasDerivAt_mono (M / 18) 3 t).congr_deriv (by push_cast; ring))
    (fun t ht => s2 t (hIoo t ht)) (by simp [hG1]; ring) (by simp)
  have s0 := ksw_bound_of_deriv (ψ := g0) (ψ' := G1) (φ := fun t => (M / 90) * t ^ (4 + 1))
    (φ' := fun t => (M / 18) * t ^ (3 + 1)) (h := h) hcg0 (by fun_prop)
    dg0
    (fun t _ => (ksw_hasDerivAt_mono (M / 90) 4 t).congr_deriv (by push_cast; ring))
    (fun t ht => s1 t (hIoo t ht)) (by simp [hg0]) (by simp)
  have := s0 h ⟨hh, le_refl h⟩
  have e : g0 h = (∫ s in (x - h)..(x + h), F 0 s)
      - h / 3 * (F 0 (x - h) + 4 * F 0 x + F 0 (x + h)) := by
    have hl := hint (x - h) ⟨le_refl _, by linarith⟩ x hxI
    have hr := hint x hxI (x + h) ⟨by linarith, le_refl _⟩
    rw [← integral_add_adjacent_intervals hl hr, integral_symm x (x - h)]
    simp only [hg0]; ring
  rw [e] at this
  calc _ ≤ M / 90 * h ^ (4 + 1) := this
    _ = M * h ^ 5 / 90 := by ring

/-- Simpson weights on `[x-h,x+h]`: `(f(x-h) + 4 f(x) + f(x+h)) / 6`. -/
def kswSimp1 (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x - h) + 4 * f x + f (x + h)) / 6

/-- The mean value `(2h)⁻¹ ∫_{x-h}^{x+h} f`. -/
def kswCellAvg1 (f : ℝ → ℝ) (x h : ℝ) : ℝ := (1 / (2 * h)) * ∫ s in (x - h)..(x + h), f s

/-- Simpson's rule, averaged form: `|(2h)⁻¹ ∫ - Simpson| ≤ M h⁴ / 180`. -/
theorem ksw_simpson_avg (F : ℕ → ℝ → ℝ) {x h M : ℝ} (hh : 0 < h)
    (hd : ∀ i < 4, ∀ s ∈ Icc (x - h) (x + h), HasDerivAt (F i) (F (i + 1) s) s)
    (hM : ∀ s ∈ Icc (x - h) (x + h), |F 4 s| ≤ M) :
    |kswCellAvg1 (F 0) x h - kswSimp1 (F 0) x h| ≤ M * h ^ 4 / 180 := by
  have := ksw_simpson_integral F hh.le hd hM
  have e : kswCellAvg1 (F 0) x h - kswSimp1 (F 0) x h
      = (1 / (2 * h)) * ((∫ s in (x - h)..(x + h), F 0 s)
        - h / 3 * (F 0 (x - h) + 4 * F 0 x + F 0 (x + h))) := by
    unfold kswCellAvg1 kswSimp1
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * h))]
  calc 1 / (2 * h) * |_| ≤ 1 / (2 * h) * (M * h ^ 5 / 90) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = M * h ^ 4 / 180 := by field_simp; ring

/-- Simpson's rule for a function `C⁴` on an open set `U` containing `[x-h,x+h]`, with the fourth
derivative bounded by `M` there. -/
theorem ksw_simpson_avg_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 4 f U) {x h M : ℝ} (hh : 0 < h) (hsub : Icc (x - h) (x + h) ⊆ U)
    (hM : ∀ s ∈ Icc (x - h) (x + h), |iteratedDeriv 4 f s| ≤ M) :
    |kswCellAvg1 f x h - kswSimp1 f x h| ≤ M * h ^ 4 / 180 := by
  have hd : ∀ i < 4, ∀ s ∈ Icc (x - h) (x + h),
      HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f s) s := by
    intro i hi s hs
    have hdiff := hf.differentiableOn_iteratedDerivWithin (m := i)
      (by exact_mod_cast hi) hU.uniqueDiffOn
    have hsU := hsub hs
    have h1 : DifferentiableAt ℝ (iteratedDerivWithin i f U) s :=
      (hdiff s hsU).differentiableAt (hU.mem_nhds hsU)
    have h2 : iteratedDerivWithin i f U =ᶠ[𝓝 s] iteratedDeriv i f :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hsU) (iteratedDerivWithin_of_isOpen hU)
    have h3 : DifferentiableAt ℝ (iteratedDeriv i f) s := h1.congr_of_eventuallyEq h2.symm
    have := h3.hasDerivAt
    rwa [← iteratedDeriv_succ] at this
  have := ksw_simpson_avg (fun i => iteratedDeriv i f) hh hd hM
  simpa [iteratedDeriv_zero] using this

/-- Simpson weights on a cell, iterated: first in the second variable, then in the first. -/
def kswSimp2 (g : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ :=
  kswSimp1 (fun x' => kswSimp1 (g x') y h) x h

/-- Cell mean `(2h)⁻² ∬ g`, as an iterated integral. -/
def kswCellAvg2 (g : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ :=
  kswCellAvg1 (fun x' => kswCellAvg1 (g x') y h) x h

/-- Parametric integrals over a rectangle are continuous in the parameter when the integrand is
jointly continuous on the rectangle. -/
theorem ksw_continuousOn_param_integral {g : ℝ → ℝ → ℝ} {a1 b1 a2 b2 : ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc a1 b1 ×ˢ Icc a2 b2))
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    ContinuousOn (fun x' => ∫ y' in a2..b2, g x' y') (Icc a1 b1) := by
  set c1 : ℝ → ℝ := fun u => max a1 (min b1 u) with hc1
  set c2 : ℝ → ℝ := fun u => max a2 (min b2 u) with hc2
  have k1 : Continuous c1 := continuous_const.max (continuous_const.min continuous_id)
  have k2 : Continuous c2 := continuous_const.max (continuous_const.min continuous_id)
  have m1 : ∀ u, c1 u ∈ Icc a1 b1 := fun u =>
    ⟨le_max_left _ _, max_le h1 (min_le_left _ _)⟩
  have m2 : ∀ u, c2 u ∈ Icc a2 b2 := fun u =>
    ⟨le_max_left _ _, max_le h2 (min_le_left _ _)⟩
  have hcont : Continuous (fun p : ℝ × ℝ => g (c1 p.1) (c2 p.2)) :=
    hc.comp_continuous ((k1.comp continuous_fst).prodMk (k2.comp continuous_snd))
      (fun p => ⟨m1 _, m2 _⟩)
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u v => g (c1 u) (c2 v)) (μ := volume) hcont a2 b2
  refine this.continuousOn.congr ?_
  intro u hu
  have e1 : c1 u = u := by
    simp only [hc1]; rw [min_eq_right hu.2, max_eq_right hu.1]
  simp only [e1]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le h2] at hv
  simp only [hc2]
  rw [min_eq_right hv.2, max_eq_right hv.1]

/-- Abstract two-dimensional Simpson estimate: if the one-dimensional Simpson errors are at most
`A1` along first-variable slices (at the three heights `y-h, y, y+h`) and at most `A2` along
second-variable slices (for all `x'` in the cell), the cell error is at most `A1 + A2`. -/
theorem ksw_simpson_cell_abstract (g : ℝ → ℝ → ℝ) {x y h A1 A2 : ℝ} (hh : 0 < h)
    (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h)))
    (hSx : ∀ y' ∈ Icc (y - h) (y + h),
      |kswCellAvg1 (fun x' => g x' y') x h - kswSimp1 (fun x' => g x' y') x h| ≤ A1)
    (hSy : ∀ x' ∈ Icc (x - h) (x + h),
      |kswCellAvg1 (g x') y h - kswSimp1 (g x') y h| ≤ A2) :
    |kswCellAvg2 g x y h - kswSimp2 g x y h| ≤ A1 + A2 := by
  have hxx : x - h ≤ x + h := by linarith
  have hyy : y - h ≤ y + h := by linarith
  -- slices
  have sl : ∀ y' ∈ Icc (y - h) (y + h), ContinuousOn (fun x' => g x' y') (Icc (x - h) (x + h)) :=
    fun y' hy' => hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x' hx' => ⟨hx', hy'⟩)
  have iy1 : y - h ∈ Icc (y - h) (y + h) := ⟨le_refl _, hyy⟩
  have iy2 : y ∈ Icc (y - h) (y + h) := ⟨by linarith, by linarith⟩
  have iy3 : y + h ∈ Icc (y - h) (y + h) := ⟨hyy, le_refl _⟩
  have ii : ∀ y' ∈ Icc (y - h) (y + h),
      IntervalIntegrable (fun x' => g x' y') volume (x - h) (x + h) := fun y' hy' =>
    (sl y' hy').intervalIntegrable_of_Icc hxx
  set a : ℝ → ℝ := fun x' => kswSimp1 (g x') y h with ha
  set b : ℝ → ℝ := fun x' => kswCellAvg1 (g x') y h with hb
  have ca : ContinuousOn a (Icc (x - h) (x + h)) := by
    have := (((sl _ iy1).add ((sl _ iy2).const_smul (4 : ℝ))).add (sl _ iy3)).div_const 6
    simpa [ha, kswSimp1] using this
  have cb : ContinuousOn b (Icc (x - h) (x + h)) := by
    exact continuousOn_const.mul (ksw_continuousOn_param_integral hc hxx hyy)
  have ia : IntervalIntegrable a volume (x - h) (x + h) := ca.intervalIntegrable_of_Icc hxx
  have ib : IntervalIntegrable b volume (x - h) (x + h) := cb.intervalIntegrable_of_Icc hxx
  -- decomposition
  have dec : kswCellAvg2 g x y h - kswSimp2 g x y h
      = (1 / (2 * h)) * (∫ s in (x - h)..(x + h), (b s - a s))
        + (kswCellAvg1 a x h - kswSimp1 a x h) := by
    unfold kswCellAvg2 kswSimp2 kswCellAvg1
    rw [intervalIntegral.integral_sub ib ia]
    simp only [kswCellAvg1, ha, hb]
    ring
  -- second term
  have t2 : |kswCellAvg1 a x h - kswSimp1 a x h| ≤ A1 := by
    have i1 := ii _ iy1
    have i2 := ii _ iy2
    have i3 := ii _ iy3
    have eint : (∫ s in (x - h)..(x + h), a s)
        = ((∫ s in (x - h)..(x + h), g s (y - h)) + 4 * (∫ s in (x - h)..(x + h), g s y)
          + (∫ s in (x - h)..(x + h), g s (y + h))) / 6 := by
      simp only [ha, kswSimp1]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (i1.add (i2.const_mul 4)) i3,
        intervalIntegral.integral_add i1 (i2.const_mul 4), intervalIntegral.integral_const_mul]
    have e : kswCellAvg1 a x h - kswSimp1 a x h
        = (1 / 6) * ((kswCellAvg1 (fun x' => g x' (y - h)) x h
              - kswSimp1 (fun x' => g x' (y - h)) x h)
          + 4 * (kswCellAvg1 (fun x' => g x' y) x h - kswSimp1 (fun x' => g x' y) x h)
          + (kswCellAvg1 (fun x' => g x' (y + h)) x h
              - kswSimp1 (fun x' => g x' (y + h)) x h)) := by
      have e0 : kswCellAvg1 a x h = (1 / (2 * h)) * (((∫ s in (x - h)..(x + h), g s (y - h))
          + 4 * (∫ s in (x - h)..(x + h), g s y) + (∫ s in (x - h)..(x + h), g s (y + h))) / 6) := by
        unfold kswCellAvg1; rw [eint]
      rw [e0]
      simp only [kswCellAvg1, kswSimp1, ha]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have b1 := hSx _ iy1
    have b2 := hSx _ iy2
    have b3 := hSx _ iy3
    have : |(kswCellAvg1 (fun x' => g x' (y - h)) x h - kswSimp1 (fun x' => g x' (y - h)) x h)
          + 4 * (kswCellAvg1 (fun x' => g x' y) x h - kswSimp1 (fun x' => g x' y) x h)
          + (kswCellAvg1 (fun x' => g x' (y + h)) x h
              - kswSimp1 (fun x' => g x' (y + h)) x h)| ≤ 6 * A1 := by
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    linarith
  -- first term
  have t1 : |(1 / (2 * h)) * (∫ s in (x - h)..(x + h), (b s - a s))| ≤ A2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * h))]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - h) (b := x + h)
      (f := fun s => b s - a s) (C := A2) (fun s hs => by
        rw [uIoc_of_le hxx] at hs
        rw [Real.norm_eq_abs]
        exact hSy s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (x + h) - (x - h))] at this
    calc 1 / (2 * h) * |∫ s in (x - h)..(x + h), (b s - a s)|
        ≤ 1 / (2 * h) * (A2 * ((x + h) - (x - h))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = A2 := by field_simp; ring
  rw [dec]
  calc _ ≤ |(1 / (2 * h)) * (∫ s in (x - h)..(x + h), (b s - a s))|
        + |kswCellAvg1 a x h - kswSimp1 a x h| := abs_add_le _ _
    _ ≤ A2 + A1 := add_le_add t1 t2
    _ = A1 + A2 := by ring

/-- Two-dimensional Simpson's rule on a lattice cell with SEPARATE fourth-derivative suprema
`M1` (first variable) and `M2` (second variable): the cell error is at most
`h⁴ (M1 + M2) / 180`. (KSW Lemma 6.1, with the correction.) -/
theorem ksw_simpson_cell {g : ℝ → ℝ → ℝ} {x y h M1 M2 : ℝ} {U1 U2 : Set ℝ} (hh : 0 < h)
    (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h)))
    (hU1 : IsOpen U1) (hU2 : IsOpen U2) (hs1 : Icc (x - h) (x + h) ⊆ U1)
    (hs2 : Icc (y - h) (y + h) ⊆ U2)
    (hf1 : ∀ y' ∈ Icc (y - h) (y + h), ContDiffOn ℝ 4 (fun x' => g x' y') U1)
    (hf2 : ∀ x' ∈ Icc (x - h) (x + h), ContDiffOn ℝ 4 (g x') U2)
    (hM1 : ∀ y' ∈ Icc (y - h) (y + h), ∀ x' ∈ Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun x'' => g x'' y') x'| ≤ M1)
    (hM2 : ∀ x' ∈ Icc (x - h) (x + h), ∀ y' ∈ Icc (y - h) (y + h),
      |iteratedDeriv 4 (g x') y'| ≤ M2) :
    |kswCellAvg2 g x y h - kswSimp2 g x y h| ≤ h ^ 4 / 180 * (M1 + M2) := by
  have := ksw_simpson_cell_abstract g (A1 := M1 * h ^ 4 / 180) (A2 := M2 * h ^ 4 / 180) hh hc
    (fun y' hy' => ksw_simpson_avg_of_contDiffOn hU1 (hf1 y' hy') hh hs1 (hM1 y' hy'))
    (fun x' hx' => ksw_simpson_avg_of_contDiffOn hU2 (hf2 x' hx') hh hs2 (hM2 x' hx'))
  calc _ ≤ _ := this
    _ = h ^ 4 / 180 * (M1 + M2) := by ring

/-- Expansion of the iterated Simpson weights into nine point values. -/
theorem ksw_simp2_expand (g : ℝ → ℝ → ℝ) (x y h : ℝ) :
    kswSimp2 g x y h =
      ((g (x - h) (y - h) + 4 * g (x - h) y + g (x - h) (y + h))
        + 4 * (g x (y - h) + 4 * g x y + g x (y + h))
        + (g (x + h) (y - h) + 4 * g (x + h) y + g (x + h) (y + h))) / 36 := by
  unfold kswSimp2 kswSimp1
  ring

/-- `∑ avg = ∑` (the Simpson weights sum to one): if each of the nine shifts of the point set `S`
by `(d₁, d₂) ∈ {-h,0,h}²` is realized, as far as values of `g` are concerned, by a bijection of
`S` (e.g. translation by a grid vector on a torus-periodic function), then
`∑_S Simpson g = ∑_S g`. -/
theorem ksw_sum_simp2 {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) (g : ℝ → ℝ → ℝ) (h : ℝ)
    (hshift : ∀ d₁ d₂ : ℝ, (d₁ = -h ∨ d₁ = 0 ∨ d₁ = h) → (d₂ = -h ∨ d₂ = 0 ∨ d₂ = h) →
      ∃ τ : ι → ι, Set.BijOn τ S S ∧
        ∀ p ∈ S, g (X p + d₁) (Y p + d₂) = g (X (τ p)) (Y (τ p))) :
    ∑ p ∈ S, kswSimp2 g (X p) (Y p) h = ∑ p ∈ S, g (X p) (Y p) := by
  have key : ∀ d₁ d₂ : ℝ, (d₁ = -h ∨ d₁ = 0 ∨ d₁ = h) → (d₂ = -h ∨ d₂ = 0 ∨ d₂ = h) →
      ∑ p ∈ S, g (X p + d₁) (Y p + d₂) = ∑ p ∈ S, g (X p) (Y p) := by
    intro d₁ d₂ h1 h2
    obtain ⟨τ, hτ, hg⟩ := hshift d₁ d₂ h1 h2
    rw [Finset.sum_congr rfl hg]
    exact Finset.sum_nbij τ (fun a ha => hτ.mapsTo ha) hτ.injOn hτ.surjOn (fun _ _ => rfl)
  have k := fun d₁ d₂ h1 h2 => key d₁ d₂ h1 h2
  have k00 := k 0 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have k01 := k 0 h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have k0m := k 0 (-h) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have k10 := k h 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have k11 := k h h (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  have k1m := k h (-h) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have km0 := k (-h) 0 (Or.inl rfl) (Or.inr (Or.inl rfl))
  have km1 := k (-h) h (Or.inl rfl) (Or.inr (Or.inr rfl))
  have kmm := k (-h) (-h) (Or.inl rfl) (Or.inl rfl)
  simp only [add_zero, ← sub_eq_add_neg] at k00 k01 k0m k10 k11 k1m km0 km1 kmm
  simp only [ksw_simp2_expand, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [k01, k0m, k10, k11, k1m, km0, km1, kmm]
  ring

/-- One-dimensional periodic grid sum: for `f` periodic with period `T = N h`,
`∑_{k<N} (2h)⁻¹ ∫_{x₀+kh-h}^{x₀+kh+h} f = h⁻¹ ∫_{x₀}^{x₀+T} f`. -/
theorem ksw_sum_cellAvg1_periodic {f : ℝ → ℝ} {x0 h T : ℝ} {N : ℕ} (hN : 0 < N) (hh : 0 < h)
    (hT : T = N * h) (hper : Function.Periodic f T)
    (hi : IntervalIntegrable f volume 0 T) :
    ∑ k ∈ Finset.range N, kswCellAvg1 f (x0 + k * h) h = (1 / h) * ∫ s in x0..(x0 + T), f s := by
  have hTne : T ≠ 0 := by rw [hT]; positivity
  have hl := hper.intervalIntegrable₀ hTne hi
  set a : ℕ → ℝ := fun k => x0 + k * h with ha
  set b : ℕ → ℝ := fun k => x0 - h + k * h with hb
  have e1 : ∑ k ∈ Finset.range N, ∫ s in a k..a (k + 1), f s = ∫ s in x0..(x0 + T), f s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hl _ _)]
    simp [ha, hT]
  have e2 : ∑ k ∈ Finset.range N, ∫ s in b k..b (k + 1), f s = ∫ s in x0..(x0 + T), f s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hl _ _)]
    have : (∫ s in b 0..b N, f s) = ∫ s in (x0 - h)..(x0 - h + T), f s := by
      simp [hb, hT]
    rw [this, hper.intervalIntegral_add_eq (x0 - h) x0]
  have e3 : ∀ k : ℕ, (∫ s in (x0 + k * h - h)..(x0 + k * h + h), f s)
      = (∫ s in b k..b (k + 1), f s) + ∫ s in a k..a (k + 1), f s := by
    intro k
    have hbk : x0 + k * h - h = b k := by simp [hb]; ring
    have hb1 : b (k + 1) = a k := by simp [hb, ha]; ring
    have ha1 : x0 + k * h + h = a (k + 1) := by simp [ha]; ring
    rw [hbk, ha1, ← integral_add_adjacent_intervals (hl (b k) (b (k + 1))) (hl (b (k + 1)) _), hb1]
  unfold kswCellAvg1
  rw [← Finset.mul_sum, Finset.sum_congr rfl (fun k _ => e3 k), Finset.sum_add_distrib, e1, e2]
  field_simp
  ring

/-- Iterated periodic grid sum on a rectangular grid: for `g` periodic with periods `T₁ = N₁ h`
in the first and `T₂ = N₂ h` in the second variable (with the stated local integrability), the
cell means of `g` over the `N₁ × N₂` grid sum to `h⁻² ∫_{x₀}^{x₀+T₁} ∫_{y₀}^{y₀+T₂} g`
(the `∑ avgint = det ∫` identity of the plan). -/
theorem ksw_sum_cellAvg2_periodic {g : ℝ → ℝ → ℝ} {x0 y0 h T1 T2 : ℝ} {N1 N2 : ℕ}
    (hN1 : 0 < N1) (hN2 : 0 < N2) (hh : 0 < h) (hT1 : T1 = N1 * h) (hT2 : T2 = N2 * h)
    (hg2 : ∀ x', Function.Periodic (g x') T2) (hg1 : ∀ y', Function.Periodic (fun x' => g x' y') T1)
    (hI2 : ∀ x' a b, IntervalIntegrable (g x') volume a b)
    (hK : ∀ c d a b, IntervalIntegrable (fun x' => ∫ v in c..d, g x' v) volume a b) :
    ∑ k ∈ Finset.range N1, ∑ l ∈ Finset.range N2,
        kswCellAvg2 g (x0 + k * h) (y0 + l * h) h
      = (1 / h) * ((1 / h) * ∫ x' in x0..(x0 + T1), ∫ v in y0..(y0 + T2), g x' v) := by
  have hT1ne : T1 ≠ 0 := by rw [hT1]; positivity
  set β : ℝ → ℝ := fun x' => ∫ v in y0..(y0 + T2), g x' v with hβ
  -- inner sum in the second variable
  have inner : ∀ x', ∑ l ∈ Finset.range N2, kswCellAvg1 (g x') (y0 + l * h) h = (1 / h) * β x' :=
    fun x' => ksw_sum_cellAvg1_periodic hN2 hh hT2 (hg2 x') (hI2 x' _ _)
  have hlin : ∀ k : ℕ, ∑ l ∈ Finset.range N2, kswCellAvg2 g (x0 + k * h) (y0 + l * h) h
      = kswCellAvg1 (fun x' => (1 / h) * β x') (x0 + k * h) h := by
    intro k
    have hint : ∀ l ∈ Finset.range N2, IntervalIntegrable
        (fun x' => kswCellAvg1 (g x') (y0 + l * h) h) volume (x0 + k * h - h) (x0 + k * h + h) :=
      fun l _ => (hK _ _ _ _).const_mul _
    have : ∀ x', (1 / h) * β x' = ∑ l ∈ Finset.range N2, kswCellAvg1 (g x') (y0 + l * h) h :=
      fun x' => (inner x').symm
    simp only [this]
    unfold kswCellAvg2 kswCellAvg1
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
    intro l hl
    exact hint l hl
  simp only [hlin]
  have hper : Function.Periodic (fun x' => (1 / h) * β x') T1 := by
    intro x'
    simp only [hβ]
    rw [show (fun v => g (x' + T1) v) = fun v => g x' v from
      funext (fun v => hg1 v x')]
  have hi : IntervalIntegrable (fun x' => (1 / h) * β x') volume 0 T1 :=
    (hK _ _ _ _).const_mul _
  rw [ksw_sum_cellAvg1_periodic hN1 hh hT1 hper hi]
  simp only [hβ]
  rw [intervalIntegral.integral_const_mul]

end

end TiltedIsing.KSWDraft

