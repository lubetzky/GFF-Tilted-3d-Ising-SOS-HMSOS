-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepGram
public import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-!
# Signed jet contractions and their positive BBF majorants

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The covariance here is
arbitrary and includes the complete derivative labels. The proof uses
the signed BBF identity and Gram–Hadamard on the whole interpolated
residual determinant, with its actual occurrence deletions. The external
extraction factor is exactly one. No bound on the cumulant is assumed.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Positive BBF sum for a selected datum, keeping every compatible
history and every actual tree-line covariance. `R` bounds each Gram row
and column, so the residual determinant costs `R^(2*(q-|T|))`. -/
@[expose] noncomputable def jetKernelOneStepWickMajorant {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (R : ℝ) : ℝ :=
  ∑ S ∈ wickSpanningTrees (V := Fin s),
    ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      ‖contractionCovarianceProduct C c‖ * R ^ (2 * (q - S.toList.length))

/-- `a`, `heven` specify the complete even input words;
`C`, `u`, `v`, `hC` are the actual full-label Gram representation;
`hR`, `hu`, `hv` are uniform row and column bounds. The conclusion bounds
the actual signed cumulant by its canonical positive tree majorant.
All interpolation parameters and fermionic signs are handled internally. -/
theorem jetKernelOneStep_cumulant_le_majorant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → H) (R : ℝ)
    (hR : 0 ≤ R) (hC : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ R) :
    ‖renormalizedVertexCumulant a C‖ ≤ jetKernelOneStepWickMajorant a C R := by
  have hb := firstTreeExternalCoefficient_norm_le C a id id
    (renormalizedExternalVectors n) heven u v hC (renormalizedExternalMonomial n)
  change ‖renormalizedVertexCumulant a C‖ ≤
    firstTreeMarkedMajorant a.blackVertex a.whiteVertex (C.submatrix id id) u v *
      renormalizedExternalExtractionCost n at hb
  rw [renormalizedExternalExtractionCost_eq_one, mul_one, Matrix.submatrix_id_id] at hb
  refine hb.trans ?_
  unfold firstTreeMarkedMajorant jetKernelOneStepWickMajorant
  apply Finset.sum_le_sum
  intro S _
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _i : Fin (q - S.toList.length), R) *
        ∏ _j : Fin (q - S.toList.length), R :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hu _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hv _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        (Finset.prod_nonneg (fun _ _ => hR))
    _ = _ := by simp [← pow_add, two_mul]

/-- The positive internal-position integrand for the actual selected
kernel. Input kernels and full labelled covariances are evaluated at
the same occurrences as in the signed contraction. -/
@[expose] noncomputable def jetKernelOneStepKernelMajorant
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (R : ℝ)
    (α : Fin n → L) (x : Fin n → X) (z : Fin (q + q) → L × X) : ℝ :=
  ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x)‖ *
    jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g z) R

/-- `A`, `B`, `hg` give the full labelled covariance's
Gram representation; `hA`, `hB` bound its rows and columns. `hmajor` is
summability of the positive spatial majorant, to be supplied by the
weighted tree-line summation. The conclusions are absolute convergence
of the signed internal sum and its norm bound. In particular a divergent
signed sum is never used to obtain a spurious zero estimate. -/
theorem jetKernelOneStepContraction_le_majorant_of_summable
    {L X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X)
    (hmajor : Summable (jetKernelOneStepKernelMajorant a g K R α x)) :
    Summable (fun z : Fin (q + q) → L × X =>
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖) ∧
    ‖jetKernelOneStepContraction a g K α x‖ ≤
      ∑' z, jetKernelOneStepKernelMajorant a g K R α x z := by
  have hb (z : Fin (q + q) → L × X) :
      ‖jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖ ≤
      jetKernelOneStepKernelMajorant a g K R α x z := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (jetKernelOneStep_cumulant_le_majorant a heven _
        (fun i => A (z (Fin.castAdd q i))) (fun j => B (z (Fin.natAdd q j)))
        R hR (fun _ _ => hg _ _) (fun _ => hA _) (fun _ => hB _)) (norm_nonneg _)
  have hs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hmajor)⟩

/-- The normalized selected coefficient obeys the same positive bound,
with exactly the product of input factorials. This is the datum-wise
kernel-to-majorant identification in the ordered norm convention.

All binders are as in the preceding theorem; the left
side is the actual normalized output divided by its output factorial.
The right side retains the positive spatial sum and input factorials. -/
theorem jetKernelOneStepNormalizedContraction_le_majorant_of_summable
    {L X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X)
    (hmajor : Summable (jetKernelOneStepKernelMajorant a g K R α x)) :
    ‖jetKernelOneStepNormalizedContraction a g K α x‖ / (n.factorial : ℝ) ≤
      (∑' z, jetKernelOneStepKernelMajorant a g K R α x z) /
        ∏ i, ((a.words i).length.factorial : ℝ) := by
  rw [jetKernelOneStepNormalizedContraction, jetKernelOneStep_datum_normalization_norm]
  exact div_le_div_of_nonneg_right
    (jetKernelOneStepContraction_le_majorant_of_summable
      a heven g A B R hR hg hA hB K α x hmajor).2 (by positivity)

/-- Abstract derivative labels can be rescaled before applying the
canonical signed BBF majorant. The tree covariances and residual Gram
matrix are then built from the same rescaled pairing.

`degree`, `scale`, `hscale`, `hA`, `hB` are the jet orders
and differentiated Gram bounds of (G2). The left side is the actual
cumulant of the rescaled full labelled matrix; the right side is its
canonical majorant, with residual Gram row bound `R`. -/
theorem jetKernelOneStep_rescaled_cumulant_le_majorant
    {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (degree : L → ℕ) (A B : L → H) (scale R : ℝ)
    (hscale : 0 < scale) (hR : 0 ≤ R)
    (hA : ∀ l, ‖A l‖ ≤ R * scale ^ degree l)
    (hB : ∀ l, ‖B l‖ ≤ R * scale ^ degree l)
    (r c : Fin q → L) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ((scale : ℂ) ^ degree (r i))⁻¹ *
        ((scale : ℂ) ^ degree (c j))⁻¹ * ⟪A (r i), B (c j)⟫_ℂ
    ‖renormalizedVertexCumulant a C‖ ≤ jetKernelOneStepWickMajorant a C R := by
  dsimp only
  exact jetKernelOneStep_cumulant_le_majorant a heven _
    (fun i => jetKernelOneStepRescaledVector scale degree A (r i))
    (fun j => jetKernelOneStepRescaledVector scale degree B (c j)) R hR
    (fun _ _ => (jetKernelOneStep_rescaled_inner scale degree degree A B _ _).symm)
    (fun _ => jetKernelOneStep_rescaled_norm scale R degree A hscale hA _)
    (fun _ => jetKernelOneStep_rescaled_norm scale R degree B hscale hB _)

end TiltedIsing.Impl.RG
