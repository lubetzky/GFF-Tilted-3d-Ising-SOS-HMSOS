-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepMarkedCofactors

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-! # Signed difference of residual determinants

The real segment between the two residual matrices uses the orthogonal
sum of their Gram spaces. This realizes the cofactor identity in the proof of Lemma 5.32 [`lem:marked-source-comparison`], including singular endpoints and singular interpolants.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

private noncomputable def gramPair {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (t : ℝ) (x : H) (y : K) : WithLp 2 (H × K) :=
  WithLp.toLp 2 ((Real.sqrt (1 - t) : ℂ) • x, (Real.sqrt t : ℂ) • y)

private theorem gramPair_inner {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x x' : H) (y y' : K) :
    ⟪gramPair t x y, gramPair t x' y'⟫_ℂ =
      (1 - (t : ℂ)) * ⟪x, x'⟫_ℂ + (t : ℂ) * ⟪y, y'⟫_ℂ := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  simp only [gramPair, WithLp.prod_inner_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
    ← Complex.ofReal_pow, Real.sq_sqrt ht, Real.sq_sqrt h, Complex.ofReal_sub,
    Complex.ofReal_one]

private theorem gramPair_norm_le {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : H) (y : K)
    (B : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖gramPair t x y‖ ≤ B := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hB : 0 ≤ B := (norm_nonneg _).trans hx
  have hh : ‖gramPair t x y‖ ^ 2 ≤ B ^ 2 := by
    rw [gramPair, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h, Real.sq_sqrt ht]
    calc
      _ ≤ (1 - t) * B ^ 2 + t * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) h)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) ht)
      _ = _ := by ring
  nlinarith [norm_nonneg (gramPair t x y)]

/-- Affine interpolation preserves the row and column bounds in their
original units. Row and column deletion can be independent. -/
theorem item5_convexGram_minor_bound {n r : ℕ} {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (L R : Fin n → H) (L' R' : Fin n → K)
    (B C : Fin n → ℝ) (hL : ∀ i, ‖L i‖ ≤ B i) (hL' : ∀ i, ‖L' i‖ ≤ B i)
    (hR : ∀ i, ‖R i‖ ≤ C i) (hR' : ∀ i, ‖R' i‖ ≤ C i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (rows cols : Fin r → Fin n) :
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟪L i, R j⟫_ℂ
    let M' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟪L' i, R' j⟫_ℂ
    ‖((M + (t : ℂ) • (M' - M)).submatrix rows cols).det‖ ≤
      (∏ i, B (rows i)) * ∏ j, C (cols j) := by
  intro M M'
  let U i := gramPair t (L i) (L' i)
  let V i := gramPair t (R i) (R' i)
  have he : M + (t : ℂ) • (M' - M) = Matrix.of fun i j => ⟪U i, V j⟫_ℂ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.of_apply,
      M, M', U, V, gramPair_inner t ht.1 ht.2]
    ring
  rw [he]
  refine (shortMemory_gram_minor_bound U V rows cols).trans ?_
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      gramPair_norm_le t ht.1 ht.2 _ _ _ (hL (rows i)) (hL' (rows i)))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
      gramPair_norm_le t ht.1 ht.2 _ _ _ (hR (cols j)) (hR' (cols j)))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hL (rows i)))

/-- The signed residual determinant difference and the sum of absolute
integrated cofactor contributions. The input bounds are on Gram vectors.
The identity and bound apply at zero marked activity and to singular
residual matrices. -/
theorem item5_gramDeterminant_difference {n : ℕ} {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (L R : Fin (n + 1) → H) (L' R' : Fin (n + 1) → K)
    (B C : ℝ) (hL : ∀ i, ‖L i‖ ≤ B) (hL' : ∀ i, ‖L' i‖ ≤ B)
    (hR : ∀ i, ‖R i‖ ≤ C) (hR' : ∀ i, ‖R' i‖ ≤ C) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => ⟪L i, R j⟫_ℂ
    let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => ⟪L' i, R' j⟫_ℂ
    let A := fun t : ℝ => M + (t : ℂ) • (M' - M)
    let mark := fun (t : ℝ) (i j : Fin (n + 1)) => jetGramEntryMark (A t) (M' - M) i j
    M'.det - M.det = (∫ t in (0 : ℝ)..1, ∑ j, ∑ i, mark t i j) ∧
      (∑ j, ∑ i, ∫ t in (0 : ℝ)..1, ‖mark t i j‖) ≤
        (B ^ n * C ^ n) * ∑ j, ∑ i, ‖(M' - M) i j‖ := by
  intro M M'
  apply torusFirstStep_markedCofactors_difference M M' (B ^ n * C ^ n)
  intro t ht i j
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    item5_convexGram_minor_bound L R L' R' (fun _ => B) (fun _ => C)
    hL hL' hR hR' t ht i.succAbove j.succAbove

end TiltedIsing.Impl.RG.Packet3
