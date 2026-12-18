-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLineJets
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import all TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import TiltedIsing.Impl.RG.JetKernelOneStepGram
import TiltedIsing.Impl.RG.InfraredCovarianceGram
import Mathlib.Tactic

/-! # One finite-shell Gram realization for all coordinate derivatives -/

public section

open scoped BigOperators InnerProductSpace ComplexConjugate TensorProduct

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The two endpoints of a differentiated native line carry separate
momentum factors in a common Hilbert space. A white derivative has
the sign of differentiation in the second position. Both norm bounds
use the full absorbed shell and its actual support (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem absorbedTorusShell_coordinateGram (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) :
    let r := ((2 : ℝ)^j)⁻¹
    let Γ := (192 * c / (Real.pi^2 * P.sqrtDisc)) * r
    let H := PiLp 2 (fun _ : {k // k ∈ irModes c L} => ℂ)
    ∃ A B : (ℕ × ℕ) → (ℝ × ℝ) → H,
      (∀ d e x y, ⟪A d x, B e y⟫_ℂ =
        (-1 : ℂ)^(e.1+e.2) *
          absorbedTorusShellCoordinate P c L j z w (d.1+e.1) (d.2+e.2) (x-y)) ∧
      (∀ d x, ‖A d x‖ ≤ Real.sqrt Γ * (c*r)^(d.1+d.2)) ∧
      (∀ e y, ‖B e y‖ ≤ Real.sqrt Γ * (c*r)^(e.1+e.2)) := by
  classical
  intro r Γ H
  let q := adaptedMode L
  let m := P.shellMultiplier c j z w
  let phase (x p : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing p (-x) : ℂ))
  let jet (d : ℕ × ℕ) (p : ℝ × ℝ) := infraredMomentumPower d.1 d.2 p
  let vec (f : ℂ → ℂ) (d : ℕ × ℕ) (x : ℝ × ℝ) : H :=
    WithLp.toLp 2 (fun k : {k // k ∈ irModes c L} =>
      ((L⁻¹ : ℝ) : ℂ) * phase x (q k.val) * conj (jet d (q k.val)) * f (m (q k.val)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [P.sqrtDisc_pos]
  have hsupp (p : ℝ × ℝ) (hm : m p ≠ 0) : planeNorm p ≤ c*r := by
    by_contra! h
    apply hm
    have hshell : P.irShell c j p = 0 := by
      rw [P.irShell_scale c j]
      apply P.irShell_zero_eq_zero_of_le c hc
      rw [planeNorm_smul, abs_of_pos (show 0 < (2:ℝ)^j by positivity)]
      have hp : c / (2 : ℝ)^j ≤ planeNorm p := by simpa [r, div_eq_mul_inv] using h.le
      exact (div_le_iff₀' (by positivity)).mp hp
    simp [m, GMT20Parameters.shellMultiplier, absorbedShell, hshell]
  have hjet (d : ℕ × ℕ) (p : ℝ × ℝ) (hm : m p ≠ 0) :
      ‖jet d p‖ ≤ (c*r)^(d.1+d.2) := by
    simp only [jet, infraredMomentumPower, norm_mul, norm_pow, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((abs_fst_le_planeNorm p).trans (hsupp p hm)) _)
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_snd_le_planeNorm p).trans (hsupp p hm)) _)
      (pow_nonneg (abs_nonneg _) _) (by positivity)
  have hbound (f : ℂ → ℂ) (hf : ∀ v, ‖f v‖ = Real.sqrt ‖v‖)
      (d : ℕ × ℕ) (x : ℝ × ℝ) : ‖vec f d x‖ ≤ Real.sqrt Γ * (c*r)^(d.1+d.2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ k : {k // k ∈ irModes c L},
      ‖((L⁻¹ : ℝ) : ℂ) * phase x (q k.val) * conj (jet d (q k.val)) * f (m (q k.val))‖ ^ 2)
        ≤ _
    have hmass := P.sum_norm_shellMultiplier_le_scale c hc hL j hz w
    have hmass' : (L ^ 2)⁻¹ * ∑ k : {k // k ∈ irModes c L}, ‖m (q k.val)‖ ≤ Γ := by
      rw [Finset.sum_coe_sort (irModes c L) (fun k => ‖m (q k)‖)]
      simpa only [Γ, r, q, m, div_eq_mul_inv] using hmass
    let R := (c*r)^(d.1+d.2)
    change _ ≤ (Real.sqrt Γ * R)^2
    calc
      _ ≤ ∑ k : {k // k ∈ irModes c L},
          R ^ 2 * ((L^2)⁻¹ * ‖m (q k.val)‖) := by
        apply Finset.sum_le_sum
        intro k _
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, norm_inv,
          Real.norm_eq_abs, abs_of_pos hL, phase, Complex.norm_exp_I_mul_ofReal, mul_one,
          hf, mul_pow, Real.sq_sqrt (norm_nonneg _), inv_pow]
        by_cases hm : m (q k.val) = 0
        · simp [hm]
        · have hjet₂ : ‖jet d (q k.val)‖ ^ 2 ≤ R ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hjet d _ hm) _
          calc
            _ ≤ (L^2)⁻¹ * R ^ 2 * ‖m (q k.val)‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjet₂ (by positivity))
                (norm_nonneg _)
            _ = _ := by ring
      _ = R ^ 2 * ((L^2)⁻¹ * ∑ k : {k // k ∈ irModes c L}, ‖m (q k.val)‖) := by
        simp only [Finset.mul_sum]
      _ ≤ (Real.sqrt Γ * R) ^ 2 := by
        rw [mul_pow (Real.sqrt Γ) R, Real.sq_sqrt hΓ, mul_comm Γ]
        exact mul_le_mul_of_nonneg_left hmass' (sq_nonneg _)
  refine ⟨vec infraredGramLeft, vec infraredGramRight, ?_,
    hbound _ (fun v => (infraredGramFactor_norms v).1),
    hbound _ (fun v => (infraredGramFactor_norms v).2)⟩
  intro d e x y
  simp only [vec,
    absorbedTorusShellCoordinate, ← Finset.sum_coe_sort (irModes c L), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hphase : conj (phase x (q k.val)) * phase y (q k.val) =
      Complex.exp (Complex.I * (momentumPairing (q k.val) (x-y) : ℂ)) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [momentumPairing, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hpow : jet d (q k.val) * conj (jet e (q k.val)) =
      (-1 : ℂ)^(e.1+e.2) * infraredMomentumPower (d.1+e.1) (d.2+e.2) (q k.val) := by
    simp only [jet, infraredMomentumPower, map_mul, map_pow, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
    rw [neg_pow (Complex.I * ((q k.val).1 : ℂ)) e.1,
      neg_pow (Complex.I * ((q k.val).2 : ℂ)) e.2]
    simp only [pow_add]
    ring
  calc
    _ = (((L ^ 2)⁻¹ : ℝ) : ℂ) *
        ((conj (phase x (q k.val)) * phase y (q k.val)) *
          (jet d (q k.val) * conj (jet e (q k.val))) *
          (conj (infraredGramLeft (m (q k.val))) * infraredGramRight (m (q k.val)))) := by
      rw [RCLike.inner_apply' (𝕜 := ℂ)]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply, Complex.ofReal_inv,
        Complex.ofReal_pow]
      ring
    _ = _ := by
      rw [hphase, hpow, infraredGramFactor_inner]
      dsimp only [q, m]
      ring

/-- The whole residual determinant retains the derivative gain of every
marked row and column. Both chiralities are in orthogonal components
of the common Gram realization, and the interpolation vectors act on
the same signed matrix as the shell covariance. -/
theorem norm_det_absorbedTorusShell_coordinateInterpolated_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (d e : Fin n → ℕ × ℕ) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) :
    let r := ((2 : ℝ)^j)⁻¹
    let Γ := (192 * c / (Real.pi^2 * P.sqrtDisc)) * r
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k =>
      ⟪α i, β k⟫_ℂ * (if (u i).1 = (v k).1 then
        (-1 : ℂ)^((e k).1+(e k).2) *
          absorbedTorusShellCoordinate P c L j z (u i).1 ((d i).1+(e k).1)
            ((d i).2+(e k).2) ((u i).2-(v k).2)
      else 0)
    ‖C.det‖ ≤ (∏ i, Real.sqrt Γ * (c*r)^((d i).1+(d i).2)) *
      (∏ k, Real.sqrt Γ * (c*r)^((e k).1+(e k).2)) := by
  classical
  intro r Γ C
  choose A B hAB hA hB using fun w => absorbedTorusShell_coordinateGram P hc hL j hz w
  let H := PiLp 2 (fun _ : {k // k ∈ irModes c L} => ℂ)
  let U (i : Fin n) : PiLp 2 (fun _ : ℤˣ => H) :=
    PiLp.single (p := 2) (u i).1 (A (u i).1 (d i) (u i).2)
  let V (k : Fin n) : PiLp 2 (fun _ : ℤˣ => H) :=
    PiLp.single (p := 2) (v k).1 (B (v k).1 (e k) (v k).2)
  have hC : C = Matrix.of fun i k => ⟪α i ⊗ₜ[ℂ] U i, β k ⊗ₜ[ℂ] V k⟫_ℂ := by
    ext i k
    dsimp only [C, Matrix.of_apply, U, V]
    rw [TensorProduct.inner_tmul, inner_chirality_single]
    congr 1
    by_cases hw : (u i).1 = (v k).1
    · simpa only [← hw, ite_true] using (hAB (u i).1 (d i) (e k) (u i).2 (v k).2).symm
    · simp only [ite_eq_right hw]
  rw [hC]
  refine (fatPatternGramHadamard (fun i => α i ⊗ₜ[ℂ] U i)
    (fun k => β k ⊗ₜ[ℂ] V k)).trans ?_
  simp_rw [TensorProduct.norm_tmul, hα, hβ, one_mul, U, V, PiLp.norm_single]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA (u i).1 (d i) (u i).2))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hB (v k).1 (e k) (v k).2))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (Finset.prod_nonneg (fun _ _ => by dsimp [r]; positivity))

end TiltedIsing.Impl.Reference.Packet7R1
