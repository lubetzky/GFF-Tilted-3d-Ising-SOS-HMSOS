-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryScaleSum
public import TiltedIsing.Impl.RG.ShortMemoryDeterminantDerivative
import Mathlib.Tactic

/-!
# Local determinant amplitudes for short-memory summation

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Bounds in this carrier are local, for a single vertex;
there is no tree-sum or short-memory field. The constructor below obtains
the determinant part from actual normalized Gram vectors. Spatial
convolution/localization estimates are separate from Gram–Hadamard.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- A vertex after shell norms and engineering dimensions have been
extracted. Its bound is local in the external degree and the strict gap,
before any scale, field-degree, or tree sum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
structure ShortMemoryVertexAmplitude (loss : ℝ) where
  value : ℕ → ℕ → ℂ
  norm_le : ∀ f g, Even f → 2 ≤ f →
    ‖value f g‖ ≤ shortMemoryVertexDecay loss f g

/-- A normalized Gram matrix, of any size including zero, has determinant
norm at most one. This also applies after tensoring with the actual forest
interpolation's unit Gram vectors. -/
theorem shortMemory_normalized_gram_det_le_one
    {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : Fin m → H) (hl : ∀ i, ‖left i‖ ≤ 1)
    (hr : ∀ j, ‖right j‖ ≤ 1) :
    ‖(Matrix.of fun i j => inner ℂ (left i) (right j)).det‖ ≤ 1 := by
  apply (gramHadamardNode m left right).trans
  have h₁ : (∏ i, ‖left i‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hl i)
  have h₂ : (∏ i, ‖right i‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hr i)
  simpa using mul_le_mul h₁ h₂ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one

/-- Construct a local vertex from its actual determinant and a scalar
spatial/localization factor. The hypothesis bounds only this scalar factor;
the determinant estimate is proved, rather than stored as a field. -/
noncomputable def shortMemoryVertexAmplitude_of_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (loss : ℝ) (size : ℕ → ℕ → ℕ)
    (left right : (f g : ℕ) → Fin (size f g) → H)
    (scalar : ℕ → ℕ → ℂ)
    (hl : ∀ f g i, ‖left f g i‖ ≤ 1) (hr : ∀ f g i, ‖right f g i‖ ≤ 1)
    (hscalar : ∀ f g, Even f → 2 ≤ f →
      ‖scalar f g‖ ≤ shortMemoryVertexDecay loss f g) :
    ShortMemoryVertexAmplitude loss where
  value f g := scalar f g * (Matrix.of fun i j => inner ℂ (left f g i) (right f g j)).det
  norm_le f g hf hf₂ := by
    rw [norm_mul]
    calc
      _ ≤ shortMemoryVertexDecay loss f g * 1 := mul_le_mul (hscalar f g hf hf₂)
        (shortMemory_normalized_gram_det_le_one (left f g) (right f g) (hl f g) (hr f g))
        (norm_nonneg _) (by unfold shortMemoryVertexDecay; positivity)
      _ = _ := mul_one _

/-- With unit Gram bounds, one parameter derivative costs at most two
choices of a field index, independently of determinant degree. The marked
entry bound `b` is the differentiated shell bound, not a determinant bound.
-/
theorem shortMemory_normalized_gram_derivative_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (left right : Fin (n + 1) → H)
    (A : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t b : ℝ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ b)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hgram : A t = Matrix.of fun i j => inner ℂ (left i) (right j)) :
    ‖deriv (fun s => (A s).det) t‖ ≤ ((n : ℝ) + 1) ^ 2 * b := by
  have hb : 0 ≤ b := (norm_nonneg (B 0 0)).trans (hB 0 0)
  calc
    _ ≤ ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ‖B i j‖ *
        ((∏ a : Fin n, ‖left (i.succAbove a)‖) *
          ∏ a : Fin n, ‖right (j.succAbove a)‖) :=
      shortMemory_gram_determinant_derivative_bound left right A B t hA hgram
    _ ≤ ∑ _j : Fin (n + 1), ∑ _i : Fin (n + 1), b := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      have h₁ : (∏ a : Fin n, ‖left (i.succAbove a)‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hl _)
      have h₂ : (∏ a : Fin n, ‖right (j.succAbove a)‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hr _)
      have hm : (∏ a : Fin n, ‖left (i.succAbove a)‖) *
          (∏ a : Fin n, ‖right (j.succAbove a)‖) ≤ 1 := by
        simpa using mul_le_mul h₁ h₂ (by positivity) zero_le_one
      simpa using mul_le_mul (hB i j) hm (by positivity) hb
    _ = _ := by simp; ring

/-- The actual product of vertex amplitudes, with polynomial field-mark
weights, is bounded after summing any correlated finite family of labels.
No hypothesis bounds a product or a sum of amplitudes. -/
theorem shortMemory_vertex_amplitude_assignment_bound (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Type*) [Fintype V] (loss : ℝ), loss ≤ 1 / 192 →
      ∀ (a : V → ShortMemoryVertexAmplitude loss)
        (S : Finset (V → ℕ × ℕ)) (d : ℕ),
      (∀ p ∈ S, d ≤ ∑ v, ((p v).2 + 1)) →
      (∀ p ∈ S, ∀ v, Even (p v).1 ∧ 2 ≤ (p v).1) →
      (∑ p ∈ S, (∏ v, (((p v).1 : ℝ) + 1) ^ r) *
        ‖∏ v, (a v).value (p v).1 (p v).2‖) ≤
        D ^ Fintype.card V * (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) := by
  obtain ⟨D, hD, hb⟩ := shortMemory_scale_degree_assignment_bound r
  refine ⟨D, hD, ?_⟩
  intro V _ loss hloss a S d hpath hf
  apply le_trans _ (hb V S d loss hloss hpath hf)
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_prod, Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro v _
  exact (a v).norm_le _ _ (hf p hp v).1 (hf p hp v).2

/-- The derivative estimate applies directly to the actual forest-
interpolated covariance. Its unit Gram vectors preserve all endpoint norms,
so differentiating a determinant still costs only two choices of field
indices (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem shortMemory_interpolated_gram_derivative_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : SimpleGraph (Fin (n + 1))) (h : Sym2 (Fin (n + 1)) → ℝ)
    (left right : Fin (n + 1) → H)
    (A : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t b : ℝ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ b)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hgram : A t = Matrix.of fun i j =>
      inner ℂ (left i) (right j) * (forestInterpolation G h i j : ℂ)) :
    ‖deriv (fun s => (A s).det) t‖ ≤ ((n : ℝ) + 1) ^ 2 * b := by
  obtain ⟨v, hinterp, hv⟩ := forestInterpolation_tensor_gram
    (V := Fin (n + 1)) (H := H) G h
  let u : Fin (n + 1) → TensorProduct ℂ H (EuclideanSpace ℂ (Fin (n + 1))) :=
    fun i => left i ⊗ₜ[ℂ] v i
  let w : Fin (n + 1) → TensorProduct ℂ H (EuclideanSpace ℂ (Fin (n + 1))) :=
    fun i => right i ⊗ₜ[ℂ] v i
  apply shortMemory_normalized_gram_derivative_bound u w A B t b
    (fun i => by simpa only [u, hv] using hl i)
    (fun i => by simpa only [w, hv] using hr i) hB hA
  rw [hgram]
  ext i j
  exact (hinterp i j (left i) (right j)).symm

end TiltedIsing.Impl.RG
