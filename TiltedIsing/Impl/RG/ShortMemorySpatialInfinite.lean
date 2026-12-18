-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialResidual
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Absolutely convergent infinite-volume GN spatial blocks

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: spanning propagators are summed in the spatial ℓ¹ norm,
while Gram determinants and Taylor remainders are estimated inside the
same sum. The root is fixed. The site carrier is arbitrary, in particular
the infinite lattice ℤ²; no finite-volume hypothesis is used.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A finite-dimensional product of nonnegative summable rows is summable
over all tuples, including coincident sites (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). The proof
enlarges every finite set of tuples to its coordinate box. -/
theorem shortMemory_infinite_product_rows
    {X : Type*} {n : ℕ} (row : Fin n → X → ℝ) (B : Fin n → ℝ)
    (hn : ∀ i x, 0 ≤ row i x) (hs : ∀ i, Summable (row i))
    (hb : ∀ i, ∑' x, row i x ≤ B i) :
    Summable (fun y : Fin n → X => ∏ i, row i (y i)) ∧
      (∑' y : Fin n → X, ∏ i, row i (y i)) ≤ ∏ i, B i := by
  have hfinite (S : Finset (Fin n → X)) :
      (∑ y ∈ S, ∏ i, row i (y i)) ≤ ∏ i, B i := by
    let box : Fin n → Finset X := fun i => S.image (fun y => y i)
    calc
      _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, row i (y i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem (fun y => y i) hy
        · intro y _ _
          exact Finset.prod_nonneg (fun i _ => hn i (y i))
      _ = ∏ i, ∑ x ∈ box i, row i x := (Finset.prod_univ_sum box row).symm
      _ ≤ ∏ i, B i := by
        apply Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg (fun x _ => hn i x))
        intro i _
        exact ((hs i).sum_le_tsum (box i) (fun x _ => hn i x)).trans (hb i)
  exact ⟨summable_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite,
    Real.tsum_le_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite⟩

/-- Infinite-volume anchored GN spatial contraction with its branching
factorial. Absolute convergence is proved separately, so the `tsum` is
never used as a substitute for convergence (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def shortMemoryInfiniteSpatialContraction
    {X : Type*} {n : ℕ} (edge child : Fin n → X → ℂ)
    (residual : (Fin n → X) → ℂ) : ℂ :=
  (Nat.factorial n : ℂ)⁻¹ * ∑' y : Fin n → X,
    (∏ i, edge i (y i) * child i (y i)) * residual y

/-- Infinite-volume weighted convolution and absolute convergence. Only
individual shell rows, input kernels and the residual factor are bounded;
the spatially contracted scalar is a conclusion (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem shortMemoryInfiniteSpatialContraction_bound
    {X : Type*} {n : ℕ} (edge child : Fin n → X → ℂ)
    (residual : (Fin n → X) → ℂ) (weight : Fin n → X → ℝ)
    (B a : Fin n → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i y, 0 ≤ weight i y) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖ * weight i y))
    (hedge : ∀ i, ∑' y, ‖edge i y‖ * weight i y ≤ B i)
    (hchild : ∀ i y, ‖child i y‖ ≤ a i)
    (hres : ∀ y, ‖residual y‖ ≤ d * ∏ i, weight i (y i)) :
    Summable (fun y : Fin n → X =>
      ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖) ∧
    ‖shortMemoryInfiniteSpatialContraction edge child residual‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * (d * ∏ i, B i * a i) := by
  have hrow := shortMemory_infinite_product_rows
    (fun i y => (‖edge i y‖ * weight i y) * a i) (fun i => B i * a i)
    (fun i y => mul_nonneg (mul_nonneg (norm_nonneg _) (hw i y)) (ha i))
    (fun i => (hs i).mul_right (a i))
    (fun i => by
      rw [(hs i).tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hedge i) (ha i))
  have hpoint (y : Fin n → X) :
      ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖ ≤
        d * ∏ i, (‖edge i (y i)‖ * weight i (y i)) * a i := by
    rw [norm_mul]
    calc
      _ ≤ (∏ i, ‖edge i (y i)‖ * a i) * (d * ∏ i, weight i (y i)) := by
        apply mul_le_mul _ (hres y) (norm_nonneg _)
          (Finset.prod_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (ha i)))
        rw [norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hchild i (y i)) (norm_nonneg _)
      _ = _ := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        ring
  have hmajor := hrow.1.mul_left d
  have habs : Summable (fun y : Fin n → X =>
      ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, ?_⟩
  unfold shortMemoryInfiniteSpatialContraction
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑' y : Fin n → X, ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖ :=
      norm_tsum_le_tsum_norm habs
    _ ≤ ∑' y : Fin n → X, d * ∏ i, (‖edge i (y i)‖ * weight i (y i)) * a i :=
      habs.tsum_le_tsum hpoint hmajor
    _ = d * ∑' y : Fin n → X, ∏ i, (‖edge i (y i)‖ * weight i (y i)) * a i :=
      hrow.1.tsum_mul_left d
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow.2 hd

/-- Taylor localization and Gram–Hadamard in an absolutely convergent
infinite spatial sum. This is the spatial formula with the actual zeroth,
first or second phase remainder (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem shortMemoryInfiniteSpatial_localized_bound
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (r : ℕ) (hr : r ≤ 2) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (edge child : Fin n → X → ℂ) (phase : (Fin n → X) → ℝ)
    (length : Fin n → X → ℝ)
    (left right : (Fin n → X) → Fin m → H) (B a : Fin n → ℝ)
    (hlen : ∀ i y, 0 ≤ length i y) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖ * (1 + length i y) ^ r))
    (hedge : ∀ i, ∑' y, ‖edge i y‖ * (1 + length i y) ^ r ≤ B i)
    (hchild : ∀ i y, ‖child i y‖ ≤ a i)
    (hphase : ∀ y, |phase y| ≤ ρ * ∏ i, (1 + length i (y i)))
    (hl : ∀ y i, ‖left y i‖ ≤ 1) (hright : ∀ y i, ‖right y i‖ ≤ 1) :
    let residual := fun y => shortMemoryLocalizationPhase r (phase y) *
      (Matrix.of fun i j => inner ℂ (left y i) (right y j)).det
    Summable (fun y : Fin n → X =>
      ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖) ∧
    ‖shortMemoryInfiniteSpatialContraction edge child residual‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * (ρ ^ r * ∏ i, B i * a i) := by
  apply shortMemoryInfiniteSpatialContraction_bound edge child _
    (fun i y => (1 + length i y) ^ r) B a (ρ ^ r) (pow_nonneg hρ _)
    (fun i y => pow_nonneg (by linarith [hlen i y]) _) ha hs hedge hchild
  intro y
  rw [norm_mul]
  calc
    _ ≤ |phase y| ^ r * 1 := mul_le_mul (shortMemoryLocalizationPhase_bound r hr _)
      (shortMemory_normalized_gram_det_le_one _ _ (hl y) (hright y))
      (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
    _ ≤ (ρ * ∏ i, (1 + length i (y i))) ^ r := by
      rw [mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) (hphase y) _
    _ = _ := by rw [mul_pow, Finset.prod_pow]

end TiltedIsing.Impl.RG
