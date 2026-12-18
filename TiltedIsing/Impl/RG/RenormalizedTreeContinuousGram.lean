-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickConvolution
public import TiltedIsing.Impl.RG.InfraredCovarianceGramShell
public import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-!
# The actual shell Gram representation at real Taylor positions

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The lattice Gram representation alone does not justify
Taylor localization of a coupled contraction. Here its actual annular
L² vectors are defined at every REAL position. The equal-modulus Fourier
factorization gives the same scale-uniform bounds there. The original
minimum-path interpolation then bounds every residual Gram determinant
at these real positions, including coincident ones.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Annular Gram factorization of the continuous inverse transform,
including its exact Fourier normalization (the proof of Lemma 5.18 [`lem:infrared-covariance`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The individual multiplier is integrable and supported in the annulus;
no determinant bound is a premise. -/
theorem renormalizedContinuousGram_of_multiplier
    (D : InfraredShellData) (j : ℕ) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m) (hsupp : ∀ q, q ∉ infraredMomentumAnnulus D j → m q = 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∫ q, ‖m q‖ ≤ B) :
    ∃ U W : (ℝ × ℝ) → InfraredMomentumL2 D j,
      (∀ x y, shellInverseFourierInterpolation m (x - y) = inner ℂ (U x) (W y)) ∧
      (∀ x, ‖U x‖ ≤ Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) ∧
      (∀ y, ‖W y‖ ≤ Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let μ := volume.restrict (infraredMomentumAnnulus D j)
  have hmi : Integrable (fun q => (N : ℂ) * m q) μ :=
    (hm.const_mul (N : ℂ)).restrict
  obtain ⟨U, W, hinner, hU, hW⟩ := infraredGram_representation hmi
  have hmass : (∫ q, ‖(N : ℂ) * m q‖ ∂μ) ≤ N * B := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [integral_const_mul]
    have he : (∫ q, ‖m q‖ ∂μ) = ∫ q, ‖m q‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq, norm_zero])
    rw [he]
    exact mul_le_mul_of_nonneg_left hbound hN.le
  refine ⟨U, W, ?_, ?_, ?_⟩
  · intro x y
    rw [← hinner]
    have he : (∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (x - y) : ℂ)) ∂μ) =
        ∫ q, (N : ℂ) * m q * Complex.exp
          (Complex.I * (momentumPairing q (x - y) : ℂ)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq]; simp)
    rw [he]
    simp [shellInverseFourierInterpolation, N, Measure.volume_eq_prod,
      RCLike.real_smul_eq_coe_mul, ← integral_const_mul, mul_assoc]
  · intro x
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr ((hU x).trans_le hmass)
  · intro y
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr ((hW y).trans_le hmass)

/-- One constant controls the actual shell Gram vectors at ALL real
positions, before scale, flavor and Taylor parameters (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The Hilbert space is the annular L² space. -/
theorem renormalizedContinuousGram_shell (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      ∃ U W : (ℝ × ℝ) → InfraredMomentumL2 D j,
        (∀ x y, shellCovarianceInterpolation D j flavor (x - y) = inner ℂ (U x) (W y)) ∧
        (∀ x, ‖U x‖ ≤ C * Real.sqrt (infraredScale D j)) ∧
        (∀ y, ‖W y‖ ≤ C * Real.sqrt (infraredScale D j)) := by
  obtain ⟨B, hB, hbound⟩ := shellMultiplier_uniform_integral_norm D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨Real.sqrt (N * B), Real.sqrt_pos.mpr (mul_pos hN hB), ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  obtain ⟨U, W, hi, hU, hW⟩ := renormalizedContinuousGram_of_multiplier D j
    (shellMultiplier D j flavor) (shellMultiplier_integrable D j flavor)
    (fun q hq => shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq)
    (B * infraredScale D j) (mul_nonneg hB.le hs.le) (hbound j flavor)
  have he : Real.sqrt (N * B) * Real.sqrt (infraredScale D j) =
      Real.sqrt (((2 * Real.pi) ^ 2)⁻¹ * (B * infraredScale D j)) := by
    rw [← Real.sqrt_mul (mul_pos hN hB).le]
    congr 1
    dsimp [N]
    ring
  exact ⟨U, W, hi, fun x => (hU x).trans_eq he.symm, fun y => (hW y).trans_eq he.symm⟩

/-- Actual interpolated Wick residual determinants at real positions
obey Gram–Hadamard with the residual size, rather than the full child
degree. The interpolation parameters are the ORIGINAL forest parameters.
This single-flavor bound includes arbitrary coincident real positions. -/
theorem renormalizedContinuousGram_residual (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor (V : Type) [Fintype V] [LinearOrder V]
      {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
      (x y : Fin q → ℝ × ℝ) (s : S → ℝ)
      (h : ContractionHistory q S.toList.length),
      ‖(wickResidualMatrix S b w
        (fun i k => shellCovarianceInterpolation D j flavor (x i - y k)) s h).det‖ ≤
          (C * Real.sqrt (infraredScale D j)) ^ (2 * (q - S.toList.length)) := by
  obtain ⟨C, hC, hgram⟩ := renormalizedContinuousGram_shell D
  refine ⟨C, hC, ?_⟩
  intro j flavor V _ _ q S b w x y s h
  obtain ⟨U, W, hi, hU, hW⟩ := hgram j flavor
  have he : (fun i k => shellCovarianceInterpolation D j flavor (x i - y k)) =
      (fun i k => inner ℂ (U (x i)) (W (y k))) := by
    funext i k
    exact hi (x i) (y k)
  rw [he]
  refine (firstTreeResidualDeterminant_le S b w (U ∘ x) (W ∘ y) s h).trans ?_
  have hn : 0 ≤ C * Real.sqrt (infraredScale D j) := by positivity
  have hp (z : Fin q → ℝ × ℝ) (A : (ℝ × ℝ) → InfraredMomentumL2 D j)
      (hA : ∀ x, ‖A x‖ ≤ C * Real.sqrt (infraredScale D j))
      (idx : Fin (q - S.toList.length) → Fin q) :
      (∏ i, ‖A (z (idx i))‖) ≤ (C * Real.sqrt (infraredScale D j)) ^ (q - S.toList.length) := by
    calc
      _ ≤ ∏ _i : Fin (q - S.toList.length), C * Real.sqrt (infraredScale D j) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _)
      _ = _ := by simp
  exact (mul_le_mul (hp x U hU _) (hp y W hW _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg hn _)).trans_eq
      (by rw [← pow_add]; congr 1; omega)

end TiltedIsing.Impl.RG
