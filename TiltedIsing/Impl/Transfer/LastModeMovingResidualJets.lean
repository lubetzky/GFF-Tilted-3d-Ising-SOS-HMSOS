-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualHessian
public import TiltedIsing.Impl.Transfer.LastModeMovingResidualNearCell
public import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.Transfer.WitnessLastModeCurvatureJets
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Directional jets on the matched quadratic normalization shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Set Lozenge Dimers Topology
open scoped ContDiff Topology

private theorem lastMode_line_deriv
    {f : (ℝ × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (q v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f (q + t • v) v) t := by
  have hline : HasDerivAt (fun t : ℝ => q + t • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add q
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline)

private theorem lastMode_line_second
    {f : (ℝ × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (q v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => f (q + t • v)))
      (iteratedFDeriv ℝ 2 f (q + t • v) (fun _ => v)) t := by
  have he : deriv (fun s : ℝ => f (q + s • v)) =
      fun s : ℝ => fderiv ℝ f (q + s • v) v :=
    funext fun s => (lastMode_line_deriv hf q v s).deriv
  rw [he, iteratedFDeriv_two_apply]
  have hline : HasDerivAt (fun s : ℝ => q + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add q
  have hdf := (contDiff_infty_iff_fderiv.mp hf).2
  exact ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt t
    ((hdf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline))

private theorem lastMode_line_second_bound
    (f : (ℝ × ℝ) → ℂ) (q v : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ 2 f q (fun _ => v)‖ ≤ ‖iteratedFDeriv ℝ 2 f q‖ * ‖v‖^2 := by
  simpa using (iteratedFDeriv ℝ 2 f q).le_opNorm (fun _ => v)

private theorem lastMode_curvature_line_jets_of_bounds (D : InfraredShellData)
    {M c B : ℝ} (hM : 0 < M) (hc₀ : 0 < c) (hB : 0 < B)
    (hjet : ∀ x, ‖iteratedFDeriv ℝ 2 D.D x‖ ≤ M)
    (hlinear : ∀ ν q, ‖q‖ < shellLocalRadius D.toShellDispersionData ν →
      c * ‖q‖ ≤ ‖linearDispersion D ν q‖)
    (hupper : ∀ ν, ‖D.differential ν‖ ≤ B) :
    let A := M / c + 2 * M * B / c^2 + 2 * M * B^2 / c^3
    ∀ (Z : ℝ), 0 < Z → ∀ ν (q v : ℝ × ℝ),
      let r := fun t : ℝ => (localDispersion D ν (q + t • v) -
        linearDispersion D ν (q + t • v)) / ((Z : ℂ) * linearDispersion D ν (q + t • v))
      q ≠ 0 → ‖q‖ < shellLocalRadius D.toShellDispersionData ν →
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ r t) ∧ ‖r 0‖ ≤ A * Z⁻¹ * ‖q‖ ∧
      ‖deriv r 0‖ ≤ A * Z⁻¹ * ‖v‖ ∧
      ∃ r₂, HasDerivAt (deriv r) r₂ 0 ∧ ‖r₂‖ ≤ A * Z⁻¹ * ‖v‖^2 / ‖q‖ := by
  have hD := D.D_gevreyTwo.1
  intro A
  intro Z hZ ν q v r hq hchart
  let L := D.differential ν
  let p := D.p ν
  let E := fun y : ℝ × ℝ => D.D (p + y) - L y
  let F := fun y => (Z : ℂ)⁻¹ * E y
  let f := fun t : ℝ => F (q + t • v)
  have hE : ContDiff ℝ ∞ E := (hD.comp (contDiff_const.add contDiff_id)).sub L.contDiff
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul hE
  have hEn (y : ℝ × ℝ) : fderiv ℝ E y = fderiv ℝ D.D (p + y) - L := by
    have hh := ((hD.differentiable (by simp) (p + y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_add p)).sub L.hasFDerivAt
    exact hh.fderiv
  have hd0 : ‖E q‖ ≤ M * ‖q‖^2 := by
    have h := infrared_quadratic_taylor_bound hD M hM.le hjet p q
    simpa only [p, D.zero, sub_zero, (D.hasDifferential ν).fderiv] using h
  have hD1 : ‖fderiv ℝ E q‖ ≤ M * ‖q‖ := by
    rw [hEn]
    change ‖fderiv ℝ D.D (p + q) - D.differential ν‖ ≤ _
    rw [← (D.hasDifferential ν).fderiv]
    exact infrared_fderiv_sub_le hD M hjet p q
  have hE2 : ‖iteratedFDeriv ℝ 2 E q‖ ≤ M := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show fderiv ℝ E = fun y => fderiv ℝ D.D (p + y) - L from funext hEn]
    have hdf := (contDiff_infty_iff_fderiv.mp hD).2
    have hcom := (((hdf.differentiable (by simp) (p + q)).hasFDerivAt.comp q
      ((hasFDerivAt_id q).const_add p)).sub_const L)
    rw [show fderiv ℝ (fun y => fderiv ℝ D.D (p + y) - L) q = _ from hcom.fderiv]
    simp only [ContinuousLinearMap.comp_id, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
    exact hjet _
  have hC : ‖(Z : ℂ)⁻¹‖ = Z⁻¹ := by simp [norm_inv, abs_of_pos hZ]
  let f₂ := (Z : ℂ)⁻¹ * iteratedFDeriv ℝ 2 E q (fun _ => v)
  have hDline : ∀ t : ℝ, HasDerivAt f
      ((Z : ℂ)⁻¹ * fderiv ℝ E (q + t • v) v) t :=
    fun t => (lastMode_line_deriv hE q v t).const_mul _
  have hf₂ : HasDerivAt (deriv f) f₂ 0 := by
    have he : deriv f = fun t => (Z : ℂ)⁻¹ * deriv (fun s : ℝ => E (q + s • v)) t := by
      funext t
      rw [(hDline t).deriv, (lastMode_line_deriv hE q v t).deriv]
    simpa only [he, f₂, zero_smul, add_zero] using (lastMode_line_second hE q v 0).const_mul ((Z : ℂ)⁻¹)
  have hl₀ : c * ‖q‖ ≤ ‖L q‖ := hlinear ν q hchart
  have hl₁ : ‖L v‖ ≤ B * ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hupper ν) (norm_nonneg _))
  have hin : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZ.le
  have hf₀ : ‖f 0‖ ≤ (M * Z⁻¹) * ‖q‖^2 := by
    simp only [f, F, zero_smul, add_zero, norm_mul, hC]
    exact (mul_le_mul_of_nonneg_left hd0 hin).trans_eq (by ring)
  have hf₁ : ‖deriv f 0‖ ≤ (M * Z⁻¹) * ‖q‖ * ‖v‖ := by
    rw [(hDline 0).deriv, zero_smul, add_zero, norm_mul, hC]
    exact (mul_le_mul_of_nonneg_left ((fderiv ℝ E q).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hD1 (norm_nonneg _))) hin).trans_eq (by ring)
  have hf₂b : ‖f₂‖ ≤ (M * Z⁻¹) * ‖v‖^2 := by
    simp only [f₂, norm_mul, hC]
    exact (mul_le_mul_of_nonneg_left ((lastMode_line_second_bound E q v).trans
      (mul_le_mul_of_nonneg_right hE2 (by positivity))) hin).trans_eq (by ring)
  have hq₀ : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have he : r = fun t : ℝ => f t / (L q + (t - 0) • L v) := by
    funext t
    simp only [r, f, F, E, p, L, localDispersion, linearDispersion, map_add, map_smul, sub_zero]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  have hline : ContDiff ℝ ∞ (fun t : ℝ => L q + (t - 0) • L v) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), L q + (t - 0) • L v ≠ 0 := by
    apply hline.continuous.continuousAt.eventually_ne
    simpa using norm_pos_iff.mp ((mul_pos hc₀ hq₀).trans_le hl₀)
  refine ⟨hn.mono (fun t ht => (hDline t).differentiableAt.div (hline.differentiable (by simp) t) ht), ?_⟩
  obtain ⟨h₀, h₁, r₂, hr₂, h₂⟩ := witnessLastMode_curvatureQuotient_jets_of_affine f
    0 (L q) (L v) f₂ hc₀ hq₀ (norm_nonneg _) (by positivity) hB.le
    (Eventually.of_forall fun t => (hDline t).differentiableAt) hf₂ hf₀ hf₁ hf₂b hl₀ hl₁
  refine ⟨h₀.trans ?_, h₁.trans ?_, r₂, hr₂, h₂.trans ?_⟩
  · rw [show M * Z⁻¹ / c = (M / c) * Z⁻¹ by ring]
    gcongr
    dsimp only [A]
    have hb : 0 ≤ 2 * M * B / c^2 := by positivity
    have hb' : 0 ≤ 2 * M * B^2 / c^3 := by positivity
    linarith only [hb, hb']
  · rw [show M * Z⁻¹ / c + M * Z⁻¹ * B / c^2 =
        (M / c + M * B / c^2) * Z⁻¹ by ring]
    gcongr
    dsimp [A]
    have h₁ : M * B / c^2 ≤ 2 * M * B / c^2 :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hM.le hB.le]) (by positivity)
    have hb : 0 ≤ 2 * M * B^2 / c^3 := by positivity
    linarith only [h₁, hb]
  · have hEq : M * Z⁻¹ / c + 2 * (M * Z⁻¹) * B / c^2 +
        2 * (M * Z⁻¹) * B^2 / c^3 = A * Z⁻¹ := by dsimp [A]; ring
    rw [hEq]

private theorem lastMode_curvature_line_jets (D : InfraredShellData) :
    ∃ A > 0, ∀ (Z : ℝ), 0 < Z → ∀ ν (q v : ℝ × ℝ),
      let r := fun t : ℝ => (localDispersion D ν (q + t • v) -
        linearDispersion D ν (q + t • v)) / ((Z : ℂ) * linearDispersion D ν (q + t • v))
      q ≠ 0 → ‖q‖ < shellLocalRadius D.toShellDispersionData ν →
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ r t) ∧ ‖r 0‖ ≤ A * Z⁻¹ * ‖q‖ ∧
      ‖deriv r 0‖ ≤ A * Z⁻¹ * ‖v‖ ∧
      ∃ r₂, HasDerivAt (deriv r) r₂ 0 ∧ ‖r₂‖ ≤ A * Z⁻¹ * ‖v‖^2 / ‖q‖ := by
  obtain ⟨hD, P, b, hP, hb, hjet⟩ := D.D_gevreyTwo
  let M := P * b ^ 2 * (Nat.factorial 2 : ℝ)^2
  have hM : 0 < M := by dsimp [M]; positivity
  let c := min (shellLocalConstant D.toShellDispersionData 0)
    (shellLocalConstant D.toShellDispersionData 1)
  have hc₀ : 0 < c := lt_min (shellLocalRadius_spec _ 0).2.1 (shellLocalRadius_spec _ 1).2.1
  have hc (ν : Fin 2) : c ≤ shellLocalConstant D.toShellDispersionData ν := by
    fin_cases ν
    · exact min_le_left _ _
    · exact min_le_right _ _
  let B := 1 + ‖D.differential 0‖ + ‖D.differential 1‖
  have hB : 0 < B := by dsimp [B]; positivity
  let A := M / c + 2 * M * B / c^2 + 2 * M * B^2 / c^3
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  exact lastMode_curvature_line_jets_of_bounds D hM hc₀ hB (hjet 2)
    (fun ν q hq => (mul_le_mul (hc ν) (momentumProductNorm_le q) (norm_nonneg _)
      (shellLocalRadius_spec _ ν).2.1.le).trans ((shellLocalRadius_spec _ ν).2.2 q (by simpa using hq)).2)
    (fun ν => by fin_cases ν <;> dsimp [B] <;>
      linarith [norm_nonneg (D.differential 0), norm_nonneg (D.differential 1)])

private theorem lastMode_cutoff_line_jets_of_bounds (D : AdaptedInfraredCutoffData)
    {C R A : ℝ} (hC : 0 < C) (hR : 0 < R) (hA : 0 ≤ A)
    (hAnorm : ‖D.A.toContinuousLinearMap‖ ≤ A)
    (hjets : ∀ i x, ‖iteratedFDeriv ℝ i (fun x => (D.shell.chi x : ℂ)) x‖ ≤
      C * R ^ i * (Nat.factorial i : ℝ)^2) :
    let B := 1 + C * (R * A) + 4 * C * (R * A)^2
    ∀ j (z : ℝ) (q v : ℝ × ℝ),
      let s := infraredScale D.shell j
      let u := fun t : ℝ => (z : ℂ) * (adaptedInfraredCutoff D j (q + t • v) : ℂ)
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ u t) ∧ ‖u 0‖ ≤ |z| ∧
      ‖deriv u 0‖ ≤ B * |z| * ‖v‖ / s ∧
      ∃ u₂, HasDerivAt (deriv u) u₂ 0 ∧ ‖u₂‖ ≤ B * |z| * ‖v‖^2 / s^2 := by
  have hχ := (isGevreyTwo_ofReal D.shell.chi_gevreyTwo).1
  intro B
  intro j z q v s u
  let L := s⁻¹ • D.A.toContinuousLinearMap
  let χ := fun x => (D.shell.chi x : ℂ)
  let g := fun x => (adaptedInfraredCutoff D j x : ℂ)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : g = χ ∘ L := by funext x; simp [g, χ, L, s, adaptedInfraredCutoff]
  have hgs : ContDiff ℝ ∞ g := hg ▸ hχ.comp L.contDiff
  have hL : ‖L‖ ≤ A / s := by
    rw [show ‖L‖ = ‖D.A.toContinuousLinearMap‖ / s by
      simp [L, norm_smul, Real.norm_of_nonneg hs.le, div_eq_inv_mul]]
    exact div_le_div_of_nonneg_right hAnorm hs.le
  have hjet (i : ℕ) : ‖iteratedFDeriv ℝ i g q‖ ≤
      C * (R * A / s)^i * (Nat.factorial i : ℝ)^2 := by
    rw [hg, L.iteratedFDeriv_comp_right (hχ.of_le (by simp) : ContDiff ℝ (i : ℕ∞ω) χ) q le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (C * R ^ i * (Nat.factorial i : ℝ)^2) * (A / s)^i := by
        gcongr
        · exact hjets _ _
      _ = _ := by rw [show R * A / s = R * (A / s) by ring, mul_pow]; ring
  have h1 : ‖fderiv ℝ g q‖ ≤ B / s := by
    rw [← norm_iteratedFDeriv_one]
    refine (hjet 1).trans ?_
    norm_num
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs.le
    dsimp only [B]
    linarith [show 0 ≤ 4 * C * (R * A)^2 by positivity]
  have h2 : ‖iteratedFDeriv ℝ 2 g q‖ ≤ B / s^2 := by
    refine (hjet 2).trans ?_
    norm_num [Nat.factorial]
    rw [div_pow, show C * ((R * A)^2 / s^2) * 4 = (4 * C * (R * A)^2) / s^2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [B]
    nlinarith [show 0 ≤ C * (R * A) by positivity]
  have hd (t : ℝ) : HasDerivAt u ((z : ℂ) * fderiv ℝ g (q + t • v) v) t :=
    (lastMode_line_deriv hgs q v t).const_mul _
  have he : deriv u = fun t => (z : ℂ) * deriv (fun s : ℝ => g (q + s • v)) t := by
    funext t
    rw [(hd t).deriv, (lastMode_line_deriv hgs q v t).deriv]
  let u₂ := (z : ℂ) * iteratedFDeriv ℝ 2 g q (fun _ => v)
  refine ⟨Eventually.of_forall fun t => (hd t).differentiableAt, ?_, ?_, u₂, ?_, ?_⟩
  · obtain ⟨ha, hb, _⟩ := lastMode_adaptedCutoff_bounds D j q
    simp only [u, zero_smul, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  · rw [(hd 0).deriv, zero_smul, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |z| * ((B / s) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (((fderiv ℝ g q).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  · simpa only [he, u₂, zero_smul, add_zero] using (lastMode_line_second hgs q v 0).const_mul (z : ℂ)
  · simp only [u₂, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |z| * ((B / s^2) * ‖v‖^2) :=
        mul_le_mul_of_nonneg_left ((lastMode_line_second_bound g q v).trans
          (mul_le_mul_of_nonneg_right h2 (by positivity))) (abs_nonneg _)
      _ = _ := by ring

private theorem lastMode_cutoff_line_jets (D : AdaptedInfraredCutoffData) :
    ∃ B > 0, ∀ j (z : ℝ) (q v : ℝ × ℝ),
      let s := infraredScale D.shell j
      let u := fun t : ℝ => (z : ℂ) * (adaptedInfraredCutoff D j (q + t • v) : ℂ)
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ u t) ∧ ‖u 0‖ ≤ |z| ∧
      ‖deriv u 0‖ ≤ B * |z| * ‖v‖ / s ∧
      ∃ u₂, HasDerivAt (deriv u) u₂ 0 ∧ ‖u₂‖ ≤ B * |z| * ‖v‖^2 / s^2 := by
  obtain ⟨hχ, C, R, hC, hR, hjets⟩ := isGevreyTwo_ofReal D.shell.chi_gevreyTwo
  let A := ‖D.A.toContinuousLinearMap‖
  let B := 1 + C * (R * A) + 4 * C * (R * A)^2
  have hB : 0 < B := by dsimp [B, A]; positivity
  refine ⟨B, hB, ?_⟩
  exact lastMode_cutoff_line_jets_of_bounds D hC hR (norm_nonneg _) le_rfl hjets

private theorem lastMode_residual_hessian_budget
    {A B Ainv S K Z z d s W u₀ u₁ u₂ r₀ r₁ r₂ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ Ainv) (_hS : 0 ≤ S)
    (hK : 0 ≤ K) (hZ : 0 < Z) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hd : 0 < d) (hs : 0 < s) (hw : 0 ≤ W) (hds : d ≤ Ainv * s) (hsZ : s ≤ S * Z)
    (hu₁₀ : 0 ≤ u₁) (hr₀₀ : 0 ≤ r₀) (hr₁₀ : 0 ≤ r₁) (hr₂₀ : 0 ≤ r₂)
    (hu₀ : u₀ ≤ z) (hu₁ : u₁ ≤ B * z * W / s) (hu₂b : u₂ ≤ B * z * W^2 / s^2)
    (hr₀ : r₀ ≤ A * Z⁻¹ * d) (hr₁ : r₁ ≤ A * Z⁻¹ * W)
    (hr₂b : r₂ ≤ A * Z⁻¹ * W^2 / d) :
    let E := 1 + B * Ainv + B * Ainv^2
    let J₀ := E + A * Ainv * S
    K^2 * (u₂ * r₀ + 2 * u₁ * r₁ + u₀ * r₂) +
      (2 * K^3) * (u₁ * r₀ + u₀ * r₁) * (u₁ + r₁) ≤
        (K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * J₀) * z * Z⁻¹ * W^2 / d := by
  intro E J₀
  have hE : 0 < E := by dsimp [E]; positivity
  have hds' : d / s ≤ Ainv := (div_le_iff₀ hs).mpr hds
  have hE₁ : B * Ainv ≤ E := by dsimp [E]; nlinarith [mul_nonneg hB (sq_nonneg Ainv)]
  have hE₂ : B * Ainv^2 ≤ E := by dsimp [E]; nlinarith [mul_nonneg hB hI]
  have hE₀ : 1 ≤ E := by dsimp [E]; nlinarith [mul_nonneg hB hI, mul_nonneg hB (sq_nonneg Ainv)]
  let a₀ := E * z
  let b₀ := A * Z⁻¹
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hu₀' : u₀ ≤ a₀ := hu₀.trans (le_mul_of_one_le_left (hz₀) hE₀)
  have hu₁' : u₁ ≤ a₀ * W / d := hu₁.trans (by
    rw [le_div_iff₀ hd]
    calc
      _ = (B * (d / s)) * z * W := by ring
      _ ≤ _ := by dsimp [a₀]; gcongr; exact (mul_le_mul_of_nonneg_left hds' hB).trans hE₁)
  have hu₂' : u₂ ≤ a₀ * W^2 / d^2 := hu₂b.trans (by
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    calc
      _ = (B * (d / s)^2) * z * W^2 := by ring
      _ ≤ _ := by
        dsimp [a₀]
        gcongr
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hds' 2) hB).trans hE₂)
  have hb₀d : b₀ * d ≤ A * Ainv * S := by
    rw [show b₀ * d = A * (d / Z) by dsimp [b₀]; ring]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    exact (div_le_iff₀ hZ).mpr (hds.trans
      ((mul_le_mul_of_nonneg_left hsZ hI).trans_eq (by ring)))
  have ht₁ : u₂ * r₀ ≤ a₀ * b₀ * W^2 / d :=
    (mul_le_mul hu₂' hr₀ hr₀₀ (by positivity)).trans_eq (by dsimp only [b₀]; field_simp)
  have ht₂ : u₁ * r₁ ≤ a₀ * b₀ * W^2 / d :=
    (mul_le_mul hu₁' hr₁ hr₁₀ (by positivity)).trans_eq (by ring)
  have ht₃ : u₀ * r₂ ≤ a₀ * b₀ * W^2 / d :=
    (mul_le_mul hu₀' hr₂b hr₂₀ ha₀).trans_eq (by ring)
  have ht₄ : u₁ * r₀ + u₀ * r₁ ≤ 2 * a₀ * b₀ * W := by
    refine (add_le_add (mul_le_mul hu₁' hr₀ hr₀₀ (by positivity))
      (mul_le_mul hu₀' hr₁ hr₁₀ ha₀)).trans_eq ?_
    dsimp only [b₀]
    field_simp
    ring
  have ht₅ : u₁ + r₁ ≤ J₀ * W / d := by
    refine (add_le_add hu₁' hr₁).trans ?_
    have haE : a₀ ≤ E := mul_le_of_le_one_right hE.le (hz₁)
    calc
      _ = (a₀ + b₀ * d) * W / d := by dsimp only [b₀]; field_simp
      _ ≤ _ := by gcongr; exact add_le_add haE hb₀d
  calc
    _ ≤ K^2 * (4 * (a₀ * b₀ * W^2 / d)) +
        (2 * K^3) * ((2 * a₀ * b₀ * W) * (J₀ * W / d)) := by
      rw [mul_assoc (2 * K^3)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul ht₄ ht₅ (by positivity) (by positivity)) (by positivity))
      linarith only [ht₁, ht₂, ht₃]
    _ = _ := by dsimp only [a₀, b₀]; ring

private theorem lastMode_planarResidual_hessian_of_bounds
    (D : AdaptedInfraredCutoffData)
    {ε c A B L₀ Ainv S : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hc : 0 < c)
    (hεc : ∀ ν, 4 * ε * ‖D.shell.differential ν‖ ≤ c)
    (hA : 0 < A) (hB : 0 < B) (hL₀ : 0 < L₀)
    (hI : 0 ≤ Ainv) (hS : 0 ≤ S)
    (hLupper : ∀ ν, ‖D.shell.differential ν‖ ≤ L₀)
    (hInv : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Ainv)
    (hscale : D.shell.dStar.1 ≤ S)
    (hLin : ∀ ν q, ‖q‖ < shellLocalRadius D.shell.toShellDispersionData ν →
      0 < ‖q‖ → 0 < ‖linearDispersion D.shell ν q‖)
    (hactive : ∀ (z Z : ℕ → ℝ), Z 0 = 1 →
      (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ j, (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε →
        c * Z j * momentumNorm q ≤
          ‖(Z j : ℂ) * (1 + (a : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell ν q +
            (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖)
    (hcurv : let shell := D.shell
    ∀ (Z : ℝ), 0 < Z → ∀ ν (q v : ℝ × ℝ),
      let r := fun t : ℝ => (localDispersion shell ν (q + t • v) -
        linearDispersion shell ν (q + t • v)) / ((Z : ℂ) * linearDispersion shell ν (q + t • v))
      q ≠ 0 → ‖q‖ < shellLocalRadius shell.toShellDispersionData ν →
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ r t) ∧ ‖r 0‖ ≤ A * Z⁻¹ * ‖q‖ ∧
      ‖deriv r 0‖ ≤ A * Z⁻¹ * ‖v‖ ∧
      ∃ r₂, HasDerivAt (deriv r) r₂ 0 ∧ ‖r₂‖ ≤ A * Z⁻¹ * ‖v‖^2 / ‖q‖)
    (hcut : ∀ j (z : ℝ) (q v : ℝ × ℝ),
      let s := infraredScale D.shell j
      let u := fun t : ℝ => (z : ℂ) * (adaptedInfraredCutoff D j (q + t • v) : ℂ)
      (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ u t) ∧ ‖u 0‖ ≤ |z| ∧
      ‖deriv u 0‖ ≤ B * |z| * ‖v‖ / s ∧
      ∃ u₂, HasDerivAt (deriv u) u₂ 0 ∧ ‖u₂‖ ≤ B * |z| * ‖v‖^2 / s^2) :
    let K := (min (1 / 2 : ℝ) (c / L₀))⁻¹
    let E := 1 + B * Ainv + B * Ainv^2
    let J₀ := E + A * Ainv * S
    ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) → ∀ j : ℕ,
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
      let f := fun t : ℝ => lastModeGridQuadraticLog D (Z j) (z j) j ν (q + t • v) -
        lastModeGridSmoothLog D (z j) j (q + t • v)
      ‖iteratedDeriv 2 f 0‖ ≤ (K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * J₀) * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖ := by
  intro K E J₀
  let m := min (1 / 2 : ℝ) (c / L₀)
  have hm : 0 < m := lt_min (by norm_num) (div_pos hc hL₀)
  have hK : 0 < K := inv_pos.mpr hm
  intro Z hZ₀ hZpos j z hsmall ν q v hq f
  let s := infraredScale D.shell j
  let d := ‖q‖
  let W := ‖v‖
  let χ := adaptedInfraredCutoff D j
  let L := linearDispersion D.shell ν
  let R := fun x => localDispersion D.shell ν x - L x
  let G (b : ℝ) (x : ℝ × ℝ) :=
    (Z j : ℂ) * (1 + (b : ℂ) * (χ x : ℂ)) * L x + R x
  let u := fun t : ℝ => (z j : ℂ) * (χ (q + t • v) : ℂ)
  let r := fun t : ℝ => R (q + t • v) / ((Z j : ℂ) * L (q + t • v))
  have hd : 0 < d := norm_pos_iff.mpr hq
  have hw : 0 ≤ W := norm_nonneg _
  have hz : |z j| ≤ 1 / 4 := (hsmall j le_rfl).trans hε₁
  have hZ : 0 < Z j := hZpos j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hline : Continuous (fun t : ℝ => q + t • v) := by fun_prop
  by_cases hsupport : q ∈ closure (Function.support χ)
  · have hds₀ : d ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * s := by
      have hcl : IsClosed {x : ℝ × ℝ | ‖x‖ ≤ (2 * ‖D.A.symm.toContinuousLinearMap‖) * s} :=
        isClosed_le continuous_norm continuous_const
      apply closure_minimal (s := Function.support χ) _ hcl hsupport
      intro x hx
      change χ x ≠ 0 at hx
      exact le_of_not_gt fun h => hx ((lastMode_adaptedCutoff_bounds D j x).2.2 h)
    have hds : d ≤ Ainv * s := hds₀.trans (mul_le_mul_of_nonneg_right hInv hs.le)
    have hchart : d < shellLocalRadius D.shell.toShellDispersionData ν := by
      have hs₀ := infraredScale_le_dStar D.shell j
      have hR : 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ <
          shellLocalRadius D.shell.toShellDispersionData ν := by
        fin_cases ν
        · exact D.adapted_chart_margin.trans_le (min_le_left _ _)
        · exact D.adapted_chart_margin.trans_le (min_le_right _ _)
      exact (hds₀.trans (mul_le_mul_of_nonneg_left hs₀ (by positivity))).trans_lt (by
        simpa only [mul_right_comm] using hR)
    obtain ⟨hr, hr₀, hr₁, r₂, hr₂, hr₂b⟩ := hcurv (Z j) hZ ν q v hq hchart
    obtain ⟨hu, hu₀, hu₁, u₂, hu₂, hu₂b⟩ := hcut j (z j) q v
    change ‖r 0‖ ≤ A * (Z j)⁻¹ * d at hr₀
    change ‖deriv r 0‖ ≤ A * (Z j)⁻¹ * W at hr₁
    change ‖r₂‖ ≤ A * (Z j)⁻¹ * W^2 / d at hr₂b
    change ‖u 0‖ ≤ |z j| at hu₀
    change ‖deriv u 0‖ ≤ B * |z j| * W / s at hu₁
    change ‖u₂‖ ≤ B * |z j| * W^2 / s^2 at hu₂b
    let a : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | n + 1 => z n
    have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + a (k + 1)) := by
      have hZn : Z k ≠ 0 := (hZpos k).ne'
      change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
      rw [show 1 + (Z (k + 1) / Z k - 1) = Z (k + 1) / Z k by ring, mul_div_cancel₀ _ hZn]
    have hhist (k : ℕ) (hk : k ≤ j) : |a k| ≤ ε := by
      cases k with
      | zero => simpa only [a, abs_zero] using hε.le
      | succ k => exact hsmall k (by omega)
    have hden (b : ℝ) (hb : |b| ≤ ε) : c * Z j * momentumNorm q ≤ ‖G b q‖ := by
      have hcl : IsClosed {x | c * Z j * momentumNorm x ≤ ‖G b x‖} := by
        have hχ : Continuous χ := D.shell.chi_gevreyTwo.1.continuous.comp
          (D.A.continuous.comp (by fun_prop))
        have hE : Continuous R := (D.shell.D_gevreyTwo.1.continuous.comp
          (continuous_const.add continuous_id)).sub (D.shell.differential ν).continuous
        have hG : Continuous (G b) := ((continuous_const.mul
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp hχ)))).mul
          (D.shell.differential ν).continuous).add hE
        have hmom : Continuous momentumNorm := by
          change Continuous (fun x : ℝ × ℝ => Real.sqrt (x.1^2 + x.2^2))
          fun_prop
        exact isClosed_le (continuous_const.mul hmom) hG.norm
      exact closure_minimal (fun x hx => by
        by_cases he : x = 0
        · subst x
          change c * Z j * momentumNorm (0 : ℝ × ℝ) ≤ ‖G b 0‖
          simpa only [momentumNorm, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide : 2 ≠ 0),
            add_zero, Real.sqrt_zero, mul_zero] using norm_nonneg (G b 0)
        · exact hactive a Z hZ₀ hstep j hhist ν x he hx b hb) hcl hsupport
    have hG₀ := hden 0 (by simpa only [abs_zero] using hε.le)
    have hG₁ := hden (z j) (hsmall j le_rfl)
    have hLn : 0 < ‖L q‖ := hLin ν q hchart hd
    have hL (x : ℝ × ℝ) : ‖L x‖ ≤ ‖D.shell.differential ν‖ * momentumNorm x :=
      ((D.shell.differential ν).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) (norm_nonneg _))
    have hLν : ‖D.shell.differential ν‖ ≤ L₀ := hLupper ν
    have hU : K⁻¹ ≤ ‖1 + u 0‖ := by
      rw [show K⁻¹ = m by dsimp only [K, m]; rw [inv_inv]]
      refine (min_le_left _ _).trans ?_
      have h := norm_sub_le (1 + u 0) (u 0)
      rw [add_sub_cancel_right, norm_one] at h
      linarith [hu₀.trans hz]
    let X := (Z j : ℂ) * L q
    have hX : 0 < ‖X‖ := by
      dsimp only [X]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
      exact mul_pos hZ hLn
    have hXne := norm_pos_iff.mp hX
    have hfact (b : ℝ) : G b q = X * (1 + r 0 + (b : ℂ) * (χ q : ℂ)) := by
      simp only [G, r, zero_smul, add_zero]
      change _ = X * (1 + R q / X + _)
      rw [mul_add X (1 + R q / X), mul_add X 1, mul_one, mul_div_cancel₀ _ hXne]
      dsimp [X]
      ring
    have hdiv (b : ℝ) (hb : c * Z j * momentumNorm q ≤ ‖G b q‖) :
        m ≤ ‖1 + r 0 + (b : ℂ) * (χ q : ℂ)‖ := by
      rw [hfact b, norm_mul] at hb
      have hxb : ‖X‖ ≤ Z j * (L₀ * momentumNorm q) := by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
        gcongr
        exact (hL q).trans (mul_le_mul_of_nonneg_right hLν (momentumNorm_nonneg _))
      refine (min_le_right _ _).trans ?_
      apply (div_le_iff₀ hL₀).mpr
      have hpos := mul_pos hZ (hd.trans_le (momentumProductNorm_le q))
      apply le_of_mul_le_mul_left (a := Z j * momentumNorm q) _ hpos
      calc
        _ = c * Z j * momentumNorm q := by ring
        _ ≤ ‖X‖ * ‖1 + r 0 + (b : ℂ) * (χ q : ℂ)‖ := hb
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right hxb (norm_nonneg (1 + r 0 + (b : ℂ) * (χ q : ℂ)))
          exact h.trans_eq (by ring)
    have hR₀ : K⁻¹ ≤ ‖1 + r 0‖ := by
      simpa only [K, inv_inv, Complex.ofReal_zero, zero_mul, add_zero] using hdiv 0 hG₀
    have hR₁ : K⁻¹ ≤ ‖1 + r 0 + u 0‖ := by
      simpa only [K, inv_inv, u, zero_smul, add_zero] using hdiv (z j) hG₁
    have hquot : ‖u 0 / (1 + r 0)‖ < 1 := by
      have hRpos : 0 < ‖1 + r 0‖ := (inv_pos.mpr hK).trans_le hR₀
      rw [norm_div, div_lt_iff₀ hRpos, one_mul]
      apply lt_of_mul_lt_mul_left (a := ‖X‖) _ hX.le
      have hG : c * Z j * momentumNorm q ≤ ‖X‖ * ‖1 + r 0‖ := by
        simpa only [hfact 0, norm_mul, Complex.ofReal_zero, zero_mul, add_zero] using hG₀
      have hXb : ‖X‖ ≤ Z j * (‖D.shell.differential ν‖ * momentumNorm q) := by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
        exact mul_le_mul_of_nonneg_left (hL q) hZ.le
      have hmom := hd.trans_le (momentumProductNorm_le q)
      calc
        _ ≤ (Z j * (‖D.shell.differential ν‖ * momentumNorm q)) * ε := by
          gcongr
          exact hu₀.trans (hsmall j le_rfl)
        _ ≤ (c * Z j * momentumNorm q) / 4 := by
          have h := mul_le_mul_of_nonneg_left (hεc ν)
            (show 0 ≤ Z j * momentumNorm q / 4 by positivity)
          convert h using 1 <;> ring
        _ < _ := lt_of_lt_of_le (by nlinarith [mul_pos (mul_pos hc hZ) hmom]) hG
    obtain ⟨f₂, hf₂, hfb⟩ := lastMode_logResidual_hasDerivAt_deriv_of_denominators
      u r 0 u₂ r₂ hu hr hu₂ hr₂ hK hU hR₀ hR₁ (hu₀.trans_lt (hz.trans_lt (by norm_num))) hquot
    have hfe : f =ᶠ[𝓝 (0 : ℝ)] fun t =>
        Complex.log (1 + u t / (1 + r t)) - Complex.log (1 + u t) := by
      have hn : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ≠ 0 := hline.continuousAt.eventually_ne (by simpa using hq)
      have hLcont : Continuous (fun t : ℝ => L (q + t • v)) :=
        (D.shell.differential ν).continuous.comp hline
      have hnL : ∀ᶠ t in 𝓝 (0 : ℝ), L (q + t • v) ≠ 0 :=
        hLcont.continuousAt.eventually_ne (by simpa using norm_pos_iff.mp hLn)
      filter_upwards [hn, hnL] with t ht htL
      simp only [f, lastModeGridQuadraticLog, ite_eq_right ht, lastModeGridSmoothLog]
      congr 3
      change u t * L (q + t • v) / (L (q + t • v) + R (q + t • v) / (Z j : ℂ)) =
        u t / (1 + r t)
      have hZn : (Z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
      have he : L (q + t • v) + R (q + t • v) / (Z j : ℂ) =
          (1 + r t) * L (q + t • v) := by
        dsimp only [r]
        field_simp
      rw [he, mul_div_mul_right _ _ htL]
    rw [show iteratedDeriv 2 f 0 = f₂ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hfe.deriv.deriv_eq, hf₂.deriv]]
    refine hfb.trans ?_
    have hZlo := lastMode_referenceNormalization_lower_of_smallRatios Z hZ₀ hZpos j
      (fun k hk => (hsmall k hk.le).trans hε₁)
    have hsZ : s ≤ S * Z j := by
      calc
        s = D.shell.dStar.1 * ((1 / 2 : ℝ)^j) := by
          dsimp [s, infraredScale]
          rw [div_eq_mul_inv, ← inv_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) j).trans hZlo)
          D.shell.dStar.property.le
        _ ≤ S * Z j := mul_le_mul_of_nonneg_right hscale hZ.le
    exact lastMode_residual_hessian_budget hA.le hB.le hI hS
      hK.le hZ (abs_nonneg _) (hz.trans (by norm_num)) hd hs hw hds hsZ
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hu₀ hu₁ hu₂b hr₀ hr₁ hr₂b
  · have hout := hline.continuousAt.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds (show q + (0 : ℝ) • v ∉ closure (Function.support χ) by
        simpa using hsupport))
    have he : f =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
      filter_upwards [hout] with t ht
      have hzχ : χ (q + t • v) = 0 := by
        by_contra h
        exact ht (subset_closure h)
      change adaptedInfraredCutoff D j (q + t • v) = 0 at hzχ
      by_cases ht₀ : q + t • v = 0 <;> simp [f, lastModeGridQuadraticLog, lastModeGridSmoothLog, ht₀, hzχ]
    rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv.deriv_eq]
    simp only [deriv_const', norm_zero]
    positivity

/-- The actual planar residual has the second directional derivative bound
of the proof of Proposition 5.37 [`prop:last-mode-source-formula`], including the early scales. The constants here may
depend on the matched dispersion. -/
theorem LastModeMatchedDispersion.planarResidual_hessian_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε > 0, ∃ B > 0, ∀ j : ℕ,
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
      let f := fun t : ℝ => lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν (q + t • v) -
        lastModeGridSmoothLog M.infrared (z j) j (q + t • v)
      ‖iteratedDeriv 2 f 0‖ ≤ B * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖ := by
  let D := M.infrared
  obtain ⟨ε, c, hε, hε₁, hc, hεc, hactive⟩ := lastMode_activeDenominator_lower_of_smallHistory D
  obtain ⟨A, hA, hcurv⟩ := lastMode_curvature_line_jets D.shell
  obtain ⟨B, hB, hcut⟩ := lastMode_cutoff_line_jets D
  let L₀ := 1 + ‖D.shell.differential 0‖ + ‖D.shell.differential 1‖
  let Ainv := 2 * ‖D.A.symm.toContinuousLinearMap‖
  let K := (min (1 / 2 : ℝ) (c / L₀))⁻¹
  let E := 1 + B * Ainv + B * Ainv^2
  let J₀ := E + A * Ainv * D.shell.dStar.1
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  have hK : 0 < K := inv_pos.mpr (lt_min (by norm_num) (div_pos hc hL₀))
  have hI : 0 ≤ Ainv := by dsimp [Ainv]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hJ : 0 < J₀ := add_pos_of_pos_of_nonneg hE
    (mul_nonneg (mul_nonneg hA.le hI) D.shell.dStar.property.le)
  refine ⟨ε, hε, K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * J₀, by positivity, ?_⟩
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  refine lastMode_planarResidual_hessian_of_bounds D hε hε₁ hc hεc hA hB hL₀ hI
    D.shell.dStar.property.le ?_ le_rfl le_rfl ?_ hactive hcurv hcut
    M.bulk.referenceNormalization hZ₀ M.bulk.referenceNormalization_pos
  · intro ν
    fin_cases ν <;> dsimp [L₀] <;>
      linarith [norm_nonneg (D.shell.differential 0), norm_nonneg (D.shell.differential 1)]
  · intro ν q hq hn
    exact (mul_pos (shellLocalRadius_spec _ ν).2.1 (hn.trans_le (momentumProductNorm_le q))).trans_le
      ((shellLocalRadius_spec _ ν).2.2 q (by simpa using hq)).2

/-- Uniform second directional derivatives of the stopped Gaussian log
residual across a fixed exact-zero family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The cutoff
is the one used by the moving first integration. -/
theorem lastMode_planarResidual_hessian_of_chart
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε > 0, ∃ B > 0,
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a →
      D.shell.D = physicalDressedDispersion (F.physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup a) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup a)) →
      D.shell.dStar.1 = F.s₀.1 → D.shell.chi = F.source.chart.chi →
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) → ∀ j : ℕ,
        let z k := Z (k + 1) / Z k - 1
        (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
        let f := fun t : ℝ => lastModeGridQuadraticLog D (Z j) (z j) j ν (q + t • v) -
          lastModeGridSmoothLog D (z j) j (q + t • v)
        ‖iteratedDeriv 2 f 0‖ ≤ B * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖ := by
  obtain ⟨ε, c, hε, hε₁, hc, hden⟩ := lastMode_uniformActiveDenominator_lower_of_smallHistory_of_chart F
  obtain ⟨c₀, P, L, hc₀, hP, hL, hdisp⟩ := lastMode_uniformActiveDispersion_bounds_of_chart F
  obtain ⟨_, C, R, hC, hR, hcutoff⟩ := isGevreyTwo_ofReal F.source.cutoffGevreyTwo
  let A := P / c₀ + 2 * P * L / c₀^2 + 2 * P * L^2 / c₀^3
  let U := 2 * (dressedSourceChartControl F.source).matrixBound
  let B := 1 + C * (R * U) + 4 * C * (R * U)^2
  let Ainv := 4 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let S := F.s₀.1
  let K := (min (1 / 2 : ℝ) (c / L))⁻¹
  let E := 1 + B * Ainv + B * Ainv^2
  let J₀ := E + A * Ainv * S
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 < U := mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hI : 0 ≤ Ainv := mul_nonneg (by norm_num) (inv_nonneg.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall).le)
  have hS : 0 ≤ S := F.s₀.property.le
  have hK : 0 < K := inv_pos.mpr (lt_min (by norm_num) (div_pos hc hL))
  have hE : 0 < E := by dsimp [E]; positivity
  have hJ : 0 < J₀ := add_pos_of_pos_of_nonneg hE (mul_nonneg (mul_nonneg hA.le hI) hS)
  refine ⟨ε, hε, K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * J₀, by positivity, ?_⟩
  intro a D hcoord hSymbol hCenter hscale hchi Z hZ₀ hZ
  obtain ⟨hεc, hactive⟩ := hden a D hcoord hSymbol hCenter hscale
  have hlower (ν : Fin 2) (q : ℝ × ℝ) :
      c₀ * ‖q‖ ≤ ‖linearDispersion D.shell ν q‖ :=
    (mul_le_mul_of_nonneg_left (momentumProductNorm_le q) hc₀.le).trans (hdisp a D hcoord hSymbol hCenter ν q).1
  have hupper (ν : Fin 2) : ‖D.shell.differential ν‖ ≤ L :=
    (hdisp a D hcoord hSymbol hCenter ν 0).2.1
  have hcurv := lastMode_curvature_line_jets_of_bounds D.shell hP hc₀ hL
    (fun q => (hdisp a D hcoord hSymbol hCenter 0 q).2.2.1) (fun ν q _ => hlower ν q) hupper
  have hcut := lastMode_cutoff_line_jets_of_bounds D hC hR hU.le
    (by rw [hcoord]; exact F.toSmall.adaptedCoordinateEquiv_norm_le a)
    (by rw [hchi]; exact hcutoff)
  refine lastMode_planarResidual_hessian_of_bounds D hε hε₁ hc hεc hA hB hL hI hS
    hupper ?_ hscale.le (fun ν q _ hq => (mul_pos hc₀ hq).trans_le (hlower ν q))
    hactive hcurv hcut Z hZ₀ hZ
  · rw [hcoord]
    have hi := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
    dsimp only [Ainv]
    linarith only [hi]

/-- Directional residual estimates for the matched dispersion. -/
theorem lastMode_planarResidual_hessian_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε > 0, ∃ B > 0,
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ j : ℕ,
        let Z := M.bulk.referenceNormalization
        let z k := Z (k + 1) / Z k - 1
        (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
        let f := fun t : ℝ => lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν (q + t • v) -
          lastModeGridSmoothLog M.infrared (z j) j (q + t • v)
        ‖iteratedDeriv 2 f 0‖ ≤ B * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖ := by
  obtain ⟨ε, hε, B, hB, h⟩ := lastMode_planarResidual_hessian_of_chart F
  refine ⟨ε, hε, B, hB, ?_⟩
  intro a β δ w Dk M hphys hchi
  have hs := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hphys)
  have hscale : M.infrared.shell.dStar.1 = F.s₀.1 := by
    change M.infrared.shell.dStar.1 = (F.physicalSetup a).s0.1
    simpa only [infraredScale, pow_zero, div_one] using hs
  have hch : M.infrared.shell.chi = F.source.chart.chi := by rw [hchi, hphys]; rfl
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact h a M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F a M hphys)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hphys))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hphys)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hphys))⟩
    hscale hch M.bulk.referenceNormalization hZ₀ M.bulk.referenceNormalization_pos

end TiltedIsing.Impl.Transfer
