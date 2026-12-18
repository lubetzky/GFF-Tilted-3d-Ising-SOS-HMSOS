-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
public import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWinding
public import TiltedIsing.Impl.RG.TorusFirstStepMarkedCofactors
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksGram
import Mathlib.Tactic

/-! # Image defects on the short lifted part of a shell

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Keep half the spatial exponent for the ordinary
image sum, and spend half on the nonzero image separation.
-/

public section
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- At a short lift the nonzero images of any shell with the source
pointwise decay retain its full scale prefactor. -/
theorem infraredTorus_short_image_difference_le
    (a b cstar : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
      (N s A : ℝ), 0 < N → 0 < s → 0 ≤ A → cstar ≤ N * s →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖τ z‖ = 1) →
      ∀ F : ℝ × ℝ → ℂ,
      (∀ u, ‖F u‖ ≤ A * Real.exp (-a * Real.sqrt (s * momentumNorm u))) →
      ∀ x : ℤ × ℤ, momentumNorm (x.1, x.2) ≤ b * N / 4 →
        ‖infraredTorusImageCovariance Γ τ (fun z => F (z.1, z.2)) x -
          F (x.1, x.2)‖ ≤ K * A *
            Real.exp (-(a / 2 * Real.sqrt (3 * b / 4)) * Real.sqrt (N * s)) := by
  obtain ⟨K, hK, hbound⟩ :=
    infraredTorus_basis_image_bound_of_decay (a / 2) b cstar (by positivity) hb hc
  refine ⟨K, hK, ?_⟩
  intro Γ P N s A hN hs hA hstop hlower τ hτ F hF x hx
  let R := 3 * b * N / 4
  let χ := τ.compAddMonoidHom Γ.subtype
  let W := Real.exp (-(a / 2) * Real.sqrt (s * R))
  let F' := fun u : ℝ × ℝ => if R ≤ momentumNorm u then F u else 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hx' : momentumNorm (x.1, x.2) < R := by dsimp [R]; nlinarith [mul_pos hb hN]
  have hF' (u : ℝ × ℝ) :
      ‖F' u‖ ≤ (A * W) * Real.exp (-(a / 2) * Real.sqrt (s * momentumNorm u)) := by
    unfold F'
    split_ifs with hu
    · apply (hF _).trans
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu hs.le)
      dsimp [W] at *
      nlinarith
    · simp only [norm_zero]
      positivity
  have hfar (γ : Γ) (hγ : γ ≠ 0) :
      R ≤ momentumNorm ((x + γ.val).1, (x + γ.val).2) := by
    have hγ' : γ.val ≠ 0 := fun h => hγ (Subtype.ext h)
    have hp : b * N ≤ momentumNorm (γ.val.1, γ.val.2) :=
      P.separation b N hb.le hN.le hlower γ hγ'
    let u := infraredEuclideanComplex (x.1, x.2)
    let v := infraredEuclideanComplex (γ.val.1, γ.val.2)
    have hv : ‖v‖ ≤ ‖u + v‖ + ‖u‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (u + v) u
    have he : u + v = infraredEuclideanComplex ((x + γ.val).1, (x + γ.val).2) := by
      apply Complex.ext <;> simp [u, v, infraredEuclideanComplex]
    rw [he, infraredEuclideanComplex_norm] at hv
    dsimp [u, v] at hv
    rw [infraredEuclideanComplex_norm, infraredEuclideanComplex_norm] at hv
    dsimp [R]
    linarith
  obtain ⟨hFsum, _⟩ := hbound Γ P N s A hN hs hA hstop hlower χ
    (fun γ => hτ γ.val) F (fun u => (hF u).trans (by
      gcongr
      have ht : 0 ≤ Real.sqrt (s * momentumNorm u) := Real.sqrt_nonneg _
      nlinarith)) x
  obtain ⟨_, hF'bound⟩ := hbound Γ P N s (A * W) hN hs (by positivity)
    hstop hlower χ (fun γ => hτ γ.val) F' hF' x
  have hsum := infraredTorusImageCovariance_sub_eq_firstStepImageRemainder Γ τ
    (fun z : ℤ × ℤ => F (z.1, z.2)) x hFsum
  have hsplit : firstStepImageRemainder Γ χ (fun z => F (z.1, z.2)) x =
      ∑' γ : Γ, χ γ * F' ((x + γ.val).1, (x + γ.val).2) := by
    unfold firstStepImageRemainder
    apply tsum_congr
    intro γ
    by_cases hγ : γ = 0
    · subst γ
      simp [F', not_le.mpr hx']
    · simp only [hγ, ite_false, F', ite_eq_left (hfar γ hγ)]
  rw [hsum, hsplit]
  refine hF'bound.trans ?_
  have hdec : Real.exp (-(a / 2 / 2) * Real.sqrt
      (s * infraredTorusDistance Γ (x : (ℤ × ℤ) ⧸ Γ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
  calc
    _ ≤ K * (A * W) := mul_le_of_le_one_right (by positivity) hdec
    _ = _ := by
      dsimp [W, R]
      rw [show s * (3 * b * N / 4) = (3 * b / 4) * (N * s) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 3 * b / 4)]
      ring_nf

/-- Convex interpolation preserves the unit bounds of two Gram systems.
The residual minors remain Gram determinants throughout the interpolation. -/
theorem finiteVolumeGram_convex_minor_le_one
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A B : Fin (n + 1) → H) (A' B' : Fin (n + 1) → E)
    (hM : ∀ i j, M i j = ⟪A i, B j⟫_ℂ)
    (hM' : ∀ i j, M' i j = ⟪A' i, B' j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (i j : Fin (n + 1)) :
    ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ 1 := by
  let U (a : H) (a' : E) : WithLp 2 (H × E) :=
    WithLp.toLp 2 ((Real.sqrt (1 - t) : ℂ) • a, (Real.sqrt t : ℂ) • a')
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hU (a : H) (a' : E) (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) : ‖U a a'‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(Real.sqrt (1 - t) : ℂ) • a‖ ^ 2 + ‖(Real.sqrt t : ℂ) • a'‖ ^ 2 ≤ 1 ^ 2
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ht', Real.sq_sqrt ht.1, one_pow]
    have h0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha 2) ht'
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a') ha' 2) ht.1
    linarith
  have hEq : M + (t : ℂ) • (M' - M) =
      Matrix.of (fun i j => inner ℂ (U (A i) (A' i)) (U (B j) (B' j))) := by
    ext i j
    simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul, WithLp.prod_inner_apply]
    change M i j + (t : ℂ) * (M' i j - M i j) =
      ⟪(Real.sqrt (1 - t) : ℂ) • A i, (Real.sqrt (1 - t) : ℂ) • B j⟫_ℂ +
      ⟪(Real.sqrt t : ℂ) • A' i, (Real.sqrt t : ℂ) • B' j⟫_ℂ
    have h0 : (Real.sqrt (1 - t) : ℂ) ^ 2 = ((1 - t : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt ht'
    have h1 : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
      exact_mod_cast Real.sq_sqrt ht.1
    simp only [inner_smul_right, inner_smul_left, Complex.conj_ofReal, ← mul_assoc,
      ← sq, h0, h1, hM i j, hM' i j, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hEq]
  refine (shortMemory_gram_minor_bound (fun i => U (A i) (A' i))
    (fun j => U (B j) (B' j)) i.succAbove j.succAbove).trans ?_
  rw [← one_mul (1 : ℝ)]
  exact mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ =>
    hU _ _ (hA (i.succAbove a)) (hA' (i.succAbove a))))
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ =>
      hU _ _ (hB (j.succAbove a)) (hB' (j.succAbove a)))) (by positivity) zero_le_one

/-- Absolute marked cofactor mass, in unit Gram coordinates. The
only degree cost is the two choices of the differentiated entry. -/
theorem finiteVolumeGram_marked_mass_le
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A B : Fin (n + 1) → H) (A' B' : Fin (n + 1) → E)
    (hM : ∀ i j, M i j = ⟪A i, B j⟫_ℂ)
    (hM' : ∀ i j, M' i j = ⟪A' i, B' j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (ε : ℝ) (hε : ∀ i j, ‖(M' - M) i j‖ ≤ ε) :
    (∑ j, ∑ i, ∫ t in (0 : ℝ)..1, ‖jetGramEntryMark
        (M + (t : ℂ) • (M' - M)) (M' - M) i j‖) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * ε := by
  refine (torusFirstStep_markedCofactors_difference M M' 1
    (finiteVolumeGram_convex_minor_le_one M M' A B A' B' hM hM' hA hB hA' hB')).2.trans ?_
  rw [one_mul]
  calc
    _ ≤ ∑ _j : Fin (n + 1), ∑ _i : Fin (n + 1), ε :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hε i j))
    _ = _ := by simp [pow_two, mul_assoc]

end TiltedIsing.Impl.RG
