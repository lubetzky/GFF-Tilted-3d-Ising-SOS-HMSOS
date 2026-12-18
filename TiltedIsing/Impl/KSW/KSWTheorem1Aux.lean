-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalize
public import TiltedIsing.Impl.KSW.KSWPiVDecomp
public import TiltedIsing.Impl.KSW.KSWPiThetaProof
public import TiltedIsing.External.Defs.KSWXi
public import TiltedIsing.External.Defs.KSWNearestNode
public import TiltedIsing.External.Defs.KSWPeriods

/-! # Auxiliary facts for the assembly of KSW Theorem 1

Uniform membership of the model Hessians for every scale `c₀ > 0`, the node-ratio bookkeeping
(`phase`/`phaseCoord`, `nodeDistance ≤ √8`, `nearestNode`), existence of the grid finsets, the
non-vanishing of the theta and product factors, and the identity `2 log ξ = main term`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- `ksw_A_mem` for every scale `c₀ > 0` (the `B` bound absorbs `ρ ≤ c₀²`). -/
theorem ksw_A_mem_gen (hS : KSWHyp P zeros H) (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ cH BH : ℝ, 0 < cH ∧ 0 < BH ∧ ∀ E : PeriodMatrix,
      wellShaped C E → 4 / c₀ ^ 2 ≤ (E.det : ℝ) → ∀ j,
        (((kswScale c₀ E : ℕ) : ℝ) ^ 2) • transformed E (H j) ∈ kswPDSet cH BH := by
  have hj := fun j => kswWellShaped_uniform (ksw_positiveNode_posDef (hS.2.2.2 j)) C
  choose c B mm RR hc hB hm hmem using hj
  have hcH : 0 < Finset.univ.inf' Finset.univ_nonempty c := (Finset.lt_inf'_iff _).2 fun j _ => hc j
  have hBH : 0 < Finset.univ.sup' Finset.univ_nonempty B :=
    lt_of_lt_of_le (hB 0) (Finset.le_sup' B (Finset.mem_univ 0))
  refine ⟨c₀ ^ 2 * Finset.univ.inf' Finset.univ_nonempty c / 4,
    c₀ ^ 2 * Finset.univ.sup' Finset.univ_nonempty B, by positivity, by positivity,
    fun E hw hdet j => ?_⟩
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  set n := kswScale c₀ E with hn
  have hsd : Real.sqrt (E.det : ℝ) ^ 2 = E.det := Real.sq_sqrt hd.le
  have hnp : (1 : ℝ) ≤ n := by linarith
  set ρ : ℝ := (n : ℝ) ^ 2 / E.det with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρlo : c₀ ^ 2 / 4 ≤ ρ := by
    rw [hρ, le_div_iff₀ hd]
    have : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn2 2
    have e : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 = c₀ ^ 2 / 4 * E.det := by
      rw [div_pow, mul_pow, hsd]; ring
    linarith
  have hρhi : ρ ≤ c₀ ^ 2 := by
    rw [hρ, div_le_iff₀ hd]
    have : (n : ℝ) ^ 2 ≤ (c₀ * Real.sqrt (E.det : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn1 2
    have e : (c₀ * Real.sqrt (E.det : ℝ)) ^ 2 = c₀ ^ 2 * E.det := by
      rw [mul_pow, hsd]
    linarith
  have hT := (hmem j E hw).1
  have e : ((n : ℝ) ^ 2) • transformed E (H j) = ρ • ((E.det : ℝ) • transformed E (H j)) := by
    rw [smul_smul, hρ, div_mul_cancel₀ _ hd.ne']
  rw [e]
  have := ksw_kswPDSet_smul hρ0 hT
  refine kswPDSet_mono ?_ ?_ this
  · have hcj : Finset.univ.inf' Finset.univ_nonempty c ≤ c j := Finset.inf'_le _ (Finset.mem_univ j)
    calc c₀ ^ 2 * Finset.univ.inf' Finset.univ_nonempty c / 4
        = c₀ ^ 2 / 4 * Finset.univ.inf' Finset.univ_nonempty c := by ring
      _ ≤ ρ * c j := mul_le_mul hρlo hcj hcH.le hρ0.le
  · have hBj : B j ≤ Finset.univ.sup' Finset.univ_nonempty B := Finset.le_sup' B (Finset.mem_univ j)
    calc ρ * B j ≤ c₀ ^ 2 * B j := mul_le_mul_of_nonneg_right hρhi (hB j).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hBj (by positivity)

theorem ksw_unit_zpow {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) : ‖z ^ k‖ = 1 := by
  rw [norm_zpow, hz, _root_.one_zpow]

theorem ksw_unit_periods {E : PeriodMatrix} {p : TorusPoint} (hp : unitTorus p) :
    unitTorus (periods E p) := by
  obtain ⟨h1, h2⟩ := hp
  unfold unitTorus periods
  simp only [norm_mul, ksw_unit_zpow h1, ksw_unit_zpow h2, mul_one, and_self]

theorem ksw_unit_nodeRatio {E : PeriodMatrix} {χ p : TorusPoint} (hχ : unitTorus χ)
    (hp : unitTorus p) : unitTorus (nodeRatio E χ p) := by
  obtain ⟨h1, h2⟩ := hχ
  obtain ⟨g1, g2⟩ := ksw_unit_periods (E := E) hp
  unfold unitTorus nodeRatio
  simp only [norm_div, h1, h2, g1, g2, div_one, and_self]

theorem ksw_nodeDistance_le {p : TorusPoint} (hp : unitTorus p) :
    nodeDistance p ≤ 3 := by
  obtain ⟨h1, h2⟩ := hp
  unfold nodeDistance
  have a1 : ‖p.1 - 1‖ ≤ 2 := by
    calc ‖p.1 - 1‖ ≤ ‖p.1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1]; norm_num
  have a2 : ‖p.2 - 1‖ ≤ 2 := by
    calc ‖p.2 - 1‖ ≤ ‖p.2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h2]; norm_num
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  nlinarith [norm_nonneg (p.1 - 1), norm_nonneg (p.2 - 1)]

theorem ksw_nodeDistance_phase (φ ψ : ℝ) : nodeDistance (phase φ, phase ψ) = kswDist φ ψ := by
  have h : ∀ x : ℝ, kswCirc (2 * Real.pi * x) = phase x := by
    intro x; unfold kswCirc phase; congr 1; push_cast; ring
  simp only [kswDist, h, nodeDistance]

theorem ksw_phaseCoord_neg (φ : ℝ) : -(1 / 2) < phaseCoord (-(phase φ)) ∧
    phaseCoord (-(phase φ)) ≤ 1 / 2 ∧ ∃ k : ℤ, phaseCoord (-(phase φ)) = φ + 1 / 2 + k := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold phaseCoord
    rw [lt_div_iff₀ (by positivity)]
    have := Complex.neg_pi_lt_arg (-(phase φ)); linarith
  · unfold phaseCoord
    rw [div_le_iff₀ (by positivity)]
    have := Complex.arg_le_pi (-(phase φ)); linarith
  · set w := -(phase φ) with hw_def
    have hn1 : ‖phase φ‖ = 1 := by
      unfold phase; rw [Complex.norm_exp]; simp
    have hw1 : ‖w‖ = 1 := by rw [hw_def, norm_neg, hn1]
    have he : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw1] at this; simpa using this
    have hw2 : w = Complex.exp (2 * Real.pi * Complex.I * ((φ + 1 / 2 : ℝ) : ℂ)) := by
      rw [hw_def]; unfold phase
      push_cast
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((φ : ℂ) + 1 / 2) =
          2 * Real.pi * Complex.I * φ + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he.trans hw2)
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp at him
    unfold phaseCoord
    rw [div_eq_iff (by positivity)]
    linarith

/-- The grid `h(φ+ℤ)` meets every bounded interval in a finite set. -/
theorem ksw_grid_finite {n : ℕ} (hn : 0 < n) (φ a b : ℝ) :
    Set.Finite {r : ℝ | (∃ i : ℤ, r = 1 / (n : ℝ) * ((i : ℝ) + φ)) ∧ a ≤ r ∧ r ≤ b} := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply Set.Finite.subset ((Set.finite_Icc (⌊(n : ℝ) * a - φ⌋) (⌈(n : ℝ) * b - φ⌉)).image
    (fun i : ℤ => 1 / (n : ℝ) * ((i : ℝ) + φ)))
  rintro r ⟨⟨i, rfl⟩, h1, h2⟩
  have e : (n : ℝ) * (1 / (n : ℝ) * ((i : ℝ) + φ)) = (i : ℝ) + φ := by field_simp
  have hx1 : (n : ℝ) * a - φ ≤ (i : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]
  have hx2 : (i : ℝ) ≤ (n : ℝ) * b - φ := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]
  refine ⟨i, ⟨?_, ?_⟩, rfl⟩
  · exact (Int.floor_mono hx1).trans_eq (Int.floor_intCast i)
  · exact (Int.ceil_intCast i).symm.trans_le (Int.ceil_mono hx2)

theorem ksw_exists_R {n : ℕ} (hn : 0 < n) (φ μ : ℝ) : ∃ R : Finset ℝ, ∀ r, r ∈ R ↔
    (∃ i : ℤ, r = 1 / (n : ℝ) * ((i : ℝ) + φ)) ∧ |r| ≤ μ := by
  refine ⟨(ksw_grid_finite hn φ (-μ) μ).toFinset, fun r => ?_⟩
  simp [abs_le]

theorem ksw_exists_S {n : ℕ} (hn : 0 < n) (ψ : ℝ) : ∃ S : Finset ℝ, ∀ s, s ∈ S ↔
    (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2 := by
  classical
  refine ⟨(ksw_grid_finite hn ψ (-(1 / 2)) (1 / 2)).toFinset.filter (fun s => s < 1 / 2),
    fun s => ?_⟩
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h, h1, h2⟩, h3⟩; exact ⟨h, h1, h3⟩
  · rintro ⟨h, h1, h3⟩; exact ⟨⟨h, h1, h3.le⟩, h3⟩

/-- Non-vanishing of the theta value and of the product at the node ratio phases. -/
theorem ksw_theta_prod_ne {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B)
    {φ ψ φm ψm : ℝ} (hφm1 : -(1 / 2) < φm) (hφm2 : φm ≤ 1 / 2)
    (hk : ∃ k : ℤ, φm = φ + 1 / 2 + k) (hl : ∃ l : ℤ, ψm = ψ + 1 / 2 + l)
    (hd : 0 < kswDist φ ψ) :
    jacobiTheta₂ ((φm : ℂ) * shape A - (ψm : ℂ)) (shape A) ≠ 0 ∧
      (∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))) ≠ 0 := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  obtain ⟨hτ, hBpos⟩ := ksw_tau_im_lower hc hA
  have hτpos : 0 < (shape A).im := lt_of_lt_of_le (by positivity) hτ
  set φ₀ : ℝ := φm + 1 / 2 with hφ₀
  have hφ₀pos : 0 < φ₀ := by rw [hφ₀]; linarith
  have hφ₀le : φ₀ ≤ 1 := by rw [hφ₀]; linarith
  have hφd : φ₀ = φ + ((k + 1 : ℤ) : ℝ) := by rw [hφ₀, hk]; push_cast; ring
  have hne : ¬ (φ₀ = 1 ∧ Complex.exp (2 * Real.pi * Complex.I * ψ) = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h2
    have hψj : ψ = j := by
      have h3 : (ψ : ℂ) = j := by
        have : (2 * Real.pi * Complex.I) * (ψ : ℂ) = (2 * Real.pi * Complex.I) * j := by
          rw [hj]; ring
        exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) this
      exact_mod_cast h3
    exact ksw_dist_ne_zero hd (-k) j ⟨by rw [hφd] at h1; push_cast at h1 ⊢; linarith, hψj⟩
  obtain ⟨-, -, -, hθ0, hG0⟩ := ksw_model_sum hτpos hφ₀pos hφ₀le hne
  have hargs : (φm : ℂ) * shape A - (ψm : ℂ) =
      (((φ₀ : ℂ) - 1 / 2) * shape A - ψ + 1 / 2) + (((-1 - l : ℤ)) : ℂ) := by
    rw [hφ₀, hl]; push_cast; ring
  refine ⟨?_, hG0⟩
  rw [hargs, ksw_theta_int]
  exact hθ0

/-- `2 log ξ` equals the main terms of `Π_cts` and `Π_θ`. -/
theorem ksw_two_log_xi (A : Hessian) (φ ψ : ℝ)
    (h1 : jacobiTheta₂ ((φ : ℂ) * shape A - ψ) (shape A) ≠ 0)
    (h2 : (∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))) ≠ 0) :
    2 * Real.log ‖jacobiTheta₂ ((φ : ℂ) * shape A - ψ) (shape A) *
        Complex.exp (Real.pi * Complex.I * shape A * (φ : ℂ) ^ 2) / eta (shape A)‖ =
      (-(1 / 6) + 2 * φ ^ 2) * kswLogQ A +
      2 * Real.log (‖jacobiTheta₂ ((φ : ℂ) * shape A - (ψ : ℂ)) (shape A)‖ /
        ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))‖) := by
  have n6 : ‖Complex.exp (Real.pi * Complex.I * shape A * (φ : ℂ) ^ 2)‖ =
      Real.exp (φ ^ 2 * kswLogQ A) := by
    rw [Complex.norm_exp]
    congr 1
    have him : (shape A).im = Real.sqrt A.det / A 1 1 := by simp [shape]
    have hre : (Real.pi * Complex.I * shape A * (φ : ℂ) ^ 2).re =
        -(Real.pi * (shape A).im * φ ^ 2) := by
      simp [Complex.mul_re, Complex.mul_im, pow_two]
    rw [hre, him, kswLogQ]; ring
  have n6b : ‖Complex.exp (Real.pi * Complex.I * shape A / 12)‖ =
      Real.exp (kswLogQ A / 12) := by
    rw [Complex.norm_exp]
    congr 1
    have him : (shape A).im = Real.sqrt A.det / A 1 1 := by simp [shape]
    have hre : (Real.pi * Complex.I * shape A / 12).re = -(Real.pi * (shape A).im) / 12 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, him, kswLogQ]
  have hθ := norm_ne_zero_iff.2 h1
  have hG := norm_ne_zero_iff.2 h2
  unfold eta
  rw [norm_div, norm_mul, norm_mul, n6, n6b]
  rw [Real.log_div (mul_ne_zero hθ (Real.exp_pos _).ne') (mul_ne_zero (Real.exp_pos _).ne' hG),
    Real.log_mul hθ (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne' hG,
    Real.log_exp, Real.log_exp, Real.log_div hθ hG]
  ring

end

end TiltedIsing.KSWDraft

