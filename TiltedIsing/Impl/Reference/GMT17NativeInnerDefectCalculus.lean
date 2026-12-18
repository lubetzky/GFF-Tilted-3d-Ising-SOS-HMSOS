-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeShellLine
public import TiltedIsing.Impl.RG.InfraredCovarianceJetCalculus
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Scale-one calculus for the common inner shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG Set Filter
open scoped ContDiff Topology

/-- A factorial-square coordinate jet bound at one momentum. -/
def InnerDefectJetBound (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) (A B : ℝ) : Prop :=
  ∀ a b : ℕ, ‖shellMultiPartial f (a, b) q‖ ≤
    A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2

theorem InnerDefectJetBound.mono {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {A B C D : ℝ}
    (h : InnerDefectJetBound f q A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAC : A ≤ C) (hBD : B ≤ D) : InnerDefectJetBound f q C D := by
  intro a b
  have hC := hA.trans hAC
  exact (h a b).trans (by gcongr)

theorem InnerDefectJetBound.mul {f g : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {A C B : ℝ} (hU : IsOpen U) (hq : q ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : InnerDefectJetBound f q A B) (h' : InnerDefectJetBound g q C B) :
    InnerDefectJetBound (fun y => f y * g y) q (A * C) (2 * B) :=
  shellMultiPartial_mul_gevreyTwo_bound hU hf hg q hq A C B hA hC hB h h'

theorem InnerDefectJetBound.const_mul {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {A B : ℝ}
    (h : InnerDefectJetBound f q A B) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    InnerDefectJetBound (fun y => z * f y) q (‖z‖ * A) B := by
  intro a b
  rw [shellMultiPartial_const_mul hf, norm_mul]
  exact (mul_le_mul_of_nonneg_left (h a b) (norm_nonneg z)).trans_eq (by ring)

theorem InnerDefectJetBound.add {f g : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {A C B : ℝ}
    (h : InnerDefectJetBound f q A B) (h' : InnerDefectJetBound g q C B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    InnerDefectJetBound (fun y => f y + g y) q (A + C) B := by
  intro a b
  rw [show (fun y => f y + g y) = (fun y => f y + 1 * g y) by simp,
    shellMultiPartial_add_const_mul hf hg, one_mul]
  exact ((norm_add_le _ _).trans (add_le_add (h a b) (h' a b))).trans_eq (by ring)

theorem InnerDefectJetBound.inv {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {δ A B : ℝ} (h : InnerDefectJetBound f q A B) (hU : IsOpen U) (hq : q ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hnz : ∀ x ∈ U, f x ≠ 0)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hlo : δ ≤ ‖f q‖) :
    InnerDefectJetBound (fun y => (f y)⁻¹) q δ⁻¹ (4 * B * (1 + δ⁻¹ * A)) :=
  shellMultiPartial_inverse_gevreyTwo hU hf hnz q hq δ A B hδ hA hB hlo h

theorem innerDefect_jetBound_zero_of_eventuallyEq {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (h : f =ᶠ[𝓝 q] (fun _ => 0)) (a b : ℕ) :
    shellMultiPartial f (a, b) q = 0 := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [(infraredDirectionalJet_congr (1, 0) a
    (infraredDirectionalJet_congr (0, 1) b h)).eq_of_nhds]
  simp [infraredDirectionalJet_const]

theorem innerDefect_radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem innerDefect_radius_le_half {k : ℕ} (hk : 1 ≤ k) : radius k ≤ 1 / 2 := by
  have h : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [radius, ← inv_eq_one_div (2 : ℝ)]
  exact inv_anti₀ (by norm_num) (by simpa using h)

theorem innerDefect_cutoff_rescale (k : ℕ) (q : ℝ × ℝ) :
    cutoff k (radius k • q) = cutoff 0 q := by
  unfold cutoff
  change theta width (2 ^ k * momentumNorm (radius k * q.1, radius k * q.2)) = _
  rw [momentumNorm_scale q _ (innerDefect_radius_pos k), radius,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), pow_zero, one_mul]

theorem innerDefect_shell_rescale (k : ℕ) (q : ℝ × ℝ) :
    shell k (radius k • q) = shell 0 q := by
  unfold shell
  rw [innerDefect_cutoff_rescale, show 0 + 1 = 1 by decide]
  congr 1
  unfold cutoff
  change theta width (2 ^ (k + 1) * momentumNorm (radius k * q.1, radius k * q.2)) = _
  rw [momentumNorm_scale q _ (innerDefect_radius_pos k), radius, pow_succ, mul_right_comm,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, pow_one, mul_comm]

theorem innerDefect_cutoffGevrey : IsGevreyTwo (fun q => (cutoff 0 q : ℂ)) := by
  let L := radius 1 • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have he : cutoff 0 = GMT17Native.cutoffLift 1 ∘ L := by
    funext q
    exact (innerDefect_cutoff_rescale 1 q).symm
  rw [he]
  exact isGevreyTwo_ofReal (isGevreyTwo_comp_continuousLinearMap _ (GMT17Native.cutoffLift_gevrey 1) L)

theorem innerDefect_shellGevrey : IsGevreyTwo (fun q => (shell 0 q : ℂ)) := by
  obtain ⟨hs, A, B, hA, hB, hj⟩ := GMT17Native.rescaledShell_gevrey
  exact isGevreyTwo_ofReal ⟨hs 1, A, B, hA, hB, hj 1⟩

/-- The closed scale-one momentum annulus supporting the inner shell. -/
def innerDefectAnnulus : Set (ℝ × ℝ) :=
  {q | Real.pi / 6 ≤ momentumNorm q ∧ momentumNorm q ≤ 2 * Real.pi / 3}

theorem innerDefectAnnulus_isClosed : IsClosed innerDefectAnnulus := by
  have hc : Continuous momentumNorm := by unfold momentumNorm; fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem innerDefectAnnulus_norm_le {q : ℝ × ℝ} (hq : q ∈ innerDefectAnnulus) : ‖q‖ ≤ 3 := by
  exact (momentumProductNorm_le q).trans (hq.2.trans (by linarith [Real.pi_lt_d2]))

theorem innerDefect_shell_zero {q : ℝ × ℝ} (hq : q ∉ innerDefectAnnulus) : shell 0 q = 0 := by
  by_contra h
  have hh := shell_annulus h
  simp only [radius, pow_zero, inv_one, mul_one] at hh
  exact hq ⟨hh.1.le, hh.2.le⟩

/-- The rescaled linear or cubic trigonometric factor in one coordinate. -/
noncomputable def innerDefectSine (r x : ℝ) : ℝ := r⁻¹ * Real.sin (r * x)

/-- The cubic Taylor remainder of sine, normalized by the third power of scale. -/
noncomputable def innerDefectCubic (r x : ℝ) : ℝ := (r ^ 3)⁻¹ * (r * x - Real.sin (r * x))

theorem innerDefectSine_smooth (r : ℝ) : ContDiff ℝ ∞ (innerDefectSine r) := by
  unfold innerDefectSine
  fun_prop

theorem innerDefectCubic_smooth (r : ℝ) : ContDiff ℝ ∞ (innerDefectCubic r) := by
  unfold innerDefectCubic
  fun_prop

private theorem abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ |x| ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x)),
    show x = 2 * (x / 2) by ring, Real.cos_two_mul']
  have h := Real.abs_sin_le_abs (x := x / 2)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hsq
  rw [sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

theorem innerDefectSine_deriv_le {r x : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hx : |x| ≤ 3)
    (n : ℕ) : |iteratedDeriv n (innerDefectSine r) x| ≤ 3 := by
  unfold innerDefectSine
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (Real.contDiff_sin : ContDiff ℝ (n : ℕ∞ω) Real.sin)]
  rcases n with _ | n
  · simp only [pow_zero, one_mul, iteratedDeriv_zero, abs_mul, abs_inv, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans ?_
    rw [abs_mul, abs_of_pos hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    exact hx
  · change |r⁻¹ * (r ^ (n + 1) * iteratedDeriv (n + 1) Real.sin (r * x))| ≤ 3
    rw [pow_succ', ← mul_assoc r⁻¹, ← mul_assoc r⁻¹, inv_mul_cancel₀ hr.ne', one_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r ^ n)]
    exact (mul_le_mul (pow_le_one₀ hr.le hr₁) (Real.abs_iteratedDeriv_sin_le_one _ _)
      (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem innerDefectCubic_deriv_le {r x : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hx : |x| ≤ 3)
    (n : ℕ) : |iteratedDeriv n (innerDefectCubic r) x| ≤ 27 := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ => t - Real.sin t) := contDiff_id.sub Real.contDiff_sin
  have he : innerDefectCubic r = fun y => (r ^ 3)⁻¹ * ((fun t => t - Real.sin t) (r * y)) := rfl
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hf.of_le (by simp))]
  rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 3)⁻¹ * r ^ n)]
  have habs : |r * x| = r * |x| := by rw [abs_mul, abs_of_pos hr]
  have hsub (m : ℕ) (y : ℝ) :
      iteratedDeriv m (fun t : ℝ => t - Real.sin t) y =
        (if m = 0 then y else if m = 1 then 1 else 0) - iteratedDeriv m Real.sin y := by
    have hi : ContDiffAt ℝ (m : ℕ∞ω) (id : ℝ → ℝ) y := contDiff_id.contDiffAt
    rw [show (fun t : ℝ => t - Real.sin t) = (fun t => id t - Real.sin t) by rfl,
      iteratedDeriv_fun_sub hi Real.contDiff_sin.contDiffAt, iteratedDeriv_id]
  rcases n with _ | _ | _ | n
  · simp only [pow_zero, mul_one, iteratedDeriv_zero]
    apply (mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (r * x)) (by positivity)).trans
    rw [habs, mul_pow]
    calc
      _ = |x| ^ 3 / 6 := by field_simp
      _ ≤ 27 := by nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 3]
  · change (r ^ 3)⁻¹ * r ^ 1 * |iteratedDeriv 1 (fun t : ℝ => t - Real.sin t) (r * x)| ≤ 27
    rw [hsub]
    simp only [pow_one, Nat.one_ne_zero, ite_false, ite_true, iteratedDeriv_one, Real.deriv_sin]
    apply (mul_le_mul_of_nonneg_left (abs_one_sub_cos_le (r * x)) (by positivity)).trans
    rw [habs, mul_pow]
    calc
      _ = |x| ^ 2 / 2 := by field_simp
      _ ≤ 27 := by nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2]
  · change (r ^ 3)⁻¹ * r ^ 2 * |iteratedDeriv 2 (fun t : ℝ => t - Real.sin t) (r * x)| ≤ 27
    have hs : iteratedDeriv 2 Real.sin = -Real.sin := by
      exact (Real.iteratedDeriv_add_one_sin 1).trans (Real.iteratedDeriv_add_one_cos 0)
    rw [hsub, hs]
    norm_num
    apply (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := r * x)) (by positivity)).trans
    rw [habs]
    calc
      _ = |x| := by field_simp
      _ ≤ 27 := hx.trans (by norm_num)
  · rw [hsub, ite_eq_right (by omega), ite_eq_right (by omega), zero_sub, abs_neg]
    have hc : (r ^ 3)⁻¹ * r ^ (n + 1 + 1 + 1) = r ^ n := by
      rw [show n + 1 + 1 + 1 = 3 + n by omega, pow_add,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hc]
    exact (mul_le_mul (pow_le_one₀ hr.le hr₁) (Real.abs_iteratedDeriv_sin_le_one _ _)
      (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- Lift a one-dimensional derivative estimate along a coordinate of the inner chart. -/
theorem innerDefect_coordJets {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (h : ∀ n x, |x| ≤ 3 → |iteratedDeriv n f x| ≤ M)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {q : ℝ × ℝ} (hq : ‖q‖ ≤ 3) :
    InnerDefectJetBound (fun y => (f (L y) : ℂ)) q M 1 := by
  have hLp : |L q| ≤ 3 := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm q).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hq)
  let g := f ∘ L
  have hg : ContDiff ℝ ∞ g := hf.comp L.contDiff
  have hgc : ContDiff ℝ ∞ (fun y => (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  intro a b
  apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hgc.contDiffOn q
    (Set.mem_univ q) a b).trans
  change ‖iteratedFDeriv ℝ (a + b) (Complex.ofRealCLM ∘ g) q‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (hg.of_le (by simp)).contDiffAt le_rfl]
  have hi := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ (a + b) f (L q)) (fun _ : Fin (a + b) => L)
  rw [← L.iteratedFDeriv_comp_right (hf.of_le (by simp)) q le_rfl,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hi
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul, one_pow, mul_one]
  refine (hi.trans ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    (h _ _ hLp))).trans ?_
  have hM := (abs_nonneg _).trans (h 0 _ hLp)
  exact le_mul_of_one_le_right hM (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (a + b)) )

end TiltedIsing.Impl.Reference.GMT17NativeShell
