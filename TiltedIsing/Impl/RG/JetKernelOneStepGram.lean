-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramUnitLabels
public import TiltedIsing.Impl.RG.FatPatternResidualGramDeterminant
import Mathlib.Tactic

/-!
# Whole-determinant Gram bounds with abstract derivative labels

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The label type is arbitrary: in the application it includes the colour,
flavour, derivative multi-index and lattice position. Rescaling is done
on vectors, before taking a determinant. In particular no expansion into
differentiated minors is used.
-/

public section
open scoped BigOperators InnerProductSpace TensorProduct
namespace TiltedIsing.Impl.RG

/-- The row or column belonging to a derivative label, in scale units. -/
@[expose] noncomputable def jetKernelOneStepRescaledVector
    {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : ℝ) (degree : L → ℕ) (A : L → H) (l : L) : H :=
  ((s : ℂ) ^ degree l)⁻¹ • A l

/-- Rescaling the derivative rows removes exactly their scale cost.

`L` is the abstract label set; `degree` is the jet order;
`hs` is the positive shell scale; `hA` is the differentiated row bound
of (G2). The conclusion is its uniform rescaled row bound.
-/
theorem jetKernelOneStep_rescaled_norm
    {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s R : ℝ) (degree : L → ℕ) (A : L → H) (hs : 0 < s)
    (hA : ∀ l, ‖A l‖ ≤ R * s ^ degree l) (l : L) :
    ‖jetKernelOneStepRescaledVector s degree A l‖ ≤ R := by
  have hp : 0 < s ^ degree l := pow_pos hs _
  simp only [jetKernelOneStepRescaledVector, norm_smul, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    (s ^ degree l)⁻¹ * ‖A l‖ ≤ (s ^ degree l)⁻¹ * (R * s ^ degree l) :=
      mul_le_mul_of_nonneg_left (hA l) (inv_nonneg.mpr hp.le)
    _ = R := by field_simp

/-- Both derivative orders act on their own row or column.

Two arbitrary label types permit separate black and white
labels. The equality is the Gram representation of the pairing rescaled
by the two inverse jet scale factors.
-/
theorem jetKernelOneStep_rescaled_inner
    {L M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : ℝ) (d : L → ℕ) (e : M → ℕ) (A : L → H) (B : M → H)
    (l : L) (m : M) :
    ⟪jetKernelOneStepRescaledVector s d A l,
      jetKernelOneStepRescaledVector s e B m⟫_ℂ =
      ((s : ℂ) ^ d l)⁻¹ * ((s : ℂ) ^ e m)⁻¹ * ⟪A l, B m⟫_ℂ := by
  simp [jetKernelOneStepRescaledVector, mul_assoc, mul_comm]

/-- Unit interpolation labels preserve the uniform jet Gram bound for
the entire remaining determinant, including coincident physical labels.

`A`, `B`, `d`, `e`, `hs`, `hA`, `hB` are (G2) with abstract
labels; `r`, `c` select the remaining occurrences; `u`, `v`, `hu`, `hv`
are the unit Gram labels of the BBF interpolation matrix. The conclusion
is the whole determinant bound with Gram constant `R²`. No injectivity
or distinct-position hypothesis occurs.
-/
theorem jetKernelOneStep_interpolated_det_bound
    {L M H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (s R : ℝ) (d : L → ℕ) (e : M → ℕ) (A : L → H) (B : M → H)
    (hs : 0 < s) (hR : 0 ≤ R)
    (hA : ∀ l, ‖A l‖ ≤ R * s ^ d l)
    (hB : ∀ m, ‖B m‖ ≤ R * s ^ e m)
    (r : Fin n → L) (c : Fin n → M) (u v : Fin n → E)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(Matrix.of fun i j => ⟪u i, v j⟫_ℂ *
      (((s : ℂ) ^ d (r i))⁻¹ * ((s : ℂ) ^ e (c j))⁻¹ *
        ⟪A (r i), B (c j)⟫_ℂ)).det‖ ≤ (R ^ 2) ^ n := by
  let Ar := fun i => jetKernelOneStepRescaledVector s d A (r i)
  let Bc := fun j => jetKernelOneStepRescaledVector s e B (c j)
  have hmatrix : (Matrix.of fun i j => ⟪u i, v j⟫_ℂ *
      (((s : ℂ) ^ d (r i))⁻¹ * ((s : ℂ) ^ e (c j))⁻¹ *
        ⟪A (r i), B (c j)⟫_ℂ)) =
      (Matrix.of fun i j => ⟪u i ⊗ₜ[ℂ] Ar i, v j ⊗ₜ[ℂ] Bc j⟫_ℂ) := by
    ext i j
    change ⟪u i, v j⟫_ℂ * _ = ⟪u i ⊗ₜ[ℂ] Ar i, v j ⊗ₜ[ℂ] Bc j⟫_ℂ
    dsimp only [Ar, Bc]
    rw [TensorProduct.inner_tmul, jetKernelOneStep_rescaled_inner]
  rw [hmatrix]
  calc
    _ ≤ (∏ i, ‖u i ⊗ₜ[ℂ] Ar i‖) * ∏ j, ‖v j ⊗ₜ[ℂ] Bc j‖ :=
      fatPatternGramHadamard _ _
    _ ≤ (∏ _i : Fin n, R) * ∏ _j : Fin n, R := by
      apply mul_le_mul
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [TensorProduct.norm_tmul, hu, one_mul]
        exact jetKernelOneStep_rescaled_norm s R d A hs hA _
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        rw [TensorProduct.norm_tmul, hv, one_mul]
        exact jetKernelOneStep_rescaled_norm s R e B hs hB _
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      · exact Finset.prod_nonneg (fun _ _ => hR)
    _ = (R ^ 2) ^ n := by simp [pow_two, mul_pow]

end TiltedIsing.Impl.RG
