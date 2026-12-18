-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryCombinatorialBounds
import Mathlib.Tactic

/-!
# Independent scale and degree sums with a reserved marked path

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: a strict scale gap is `g+1`. Every vertex retains
`(f/192+1/16)(g+1)` after reserving `α=7/8`. In particular the degree
reserve survives summation over gaps. These estimates concern actual
finite sets of assignments, with arbitrary correlations between vertices;
the Cartesian-product sum is only an upper bound.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The normalization-corrected dimensional decay at a nonconstant
vertex, with `g+1` the strict scale gap (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def shortMemoryVertexDecay (loss : ℝ) (f g : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f) *
    ((g : ℝ) + 1)))

/-- Separating marked-path decay leaves a summable reserve in BOTH the
scale gap and the field degree. -/
theorem shortMemory_vertex_decay_split (f g : ℕ) (hf : Even f) (hf₂ : 2 ≤ f)
    {loss : ℝ} (hloss : loss ≤ 1 / 192) :
    shortMemoryVertexDecay loss f g ≤
      (2 : ℝ) ^ (-(recursionDerivativeExponent * ((g : ℝ) + 1))) *
        ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ g *
        (2 : ℝ) ^ (-((1 / 192 : ℝ) * (f : ℝ))) := by
  have hr := shortMemory_chain_and_degree_reserve f hf hf₂ hloss
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hf₀ : 0 ≤ (f : ℝ) := Nat.cast_nonneg f
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  unfold shortMemoryVertexDecay recursionDerivativeExponent
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (g : ℝ) + 1)
  nlinarith [mul_nonneg hg hf₀]

/-- The positive residual vertex weight, including a fixed number of
field marks. No degree or range cutoff occurs in its definition. -/
@[expose] noncomputable def shortMemoryResidualWeight (r : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((p.1 : ℝ) + 1) ^ r * (2 : ℝ) ^ (-((1 / 192 : ℝ) * (p.1 : ℝ))) *
    ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ p.2

theorem shortMemoryResidualWeight_nonneg (r : ℕ) (p : ℕ × ℕ) :
    0 ≤ shortMemoryResidualWeight r p := by
  unfold shortMemoryResidualWeight
  positivity

/-- A single vertex's residual scale/degree sum is bounded by an absolute
constant (depending only on the fixed polynomial mark count). The input
finite set may impose arbitrary joint restrictions on degree and gap. -/
theorem shortMemory_residual_vertex_sum_bound (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ S : Finset (ℕ × ℕ),
      (∑ p ∈ S, shortMemoryResidualWeight r p) ≤ D := by
  obtain ⟨K, hK, hdegree⟩ :=
    shortMemory_degree_marks_finite_sum_bound (1 / 192) (by norm_num) r
  let q : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hs : Summable (fun g : ℕ => q ^ g) := shortMemory_chain_residual_summable
  let B : ℝ := ∑' g : ℕ, q ^ g
  have hB : 0 ≤ B := tsum_nonneg (fun _ => pow_nonneg hq _)
  refine ⟨1 + K * B, by nlinarith [mul_nonneg hK.le hB], ?_⟩
  intro S
  have hsubset : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  calc
    _ ≤ ∑ p ∈ (S.image Prod.fst) ×ˢ (S.image Prod.snd),
        shortMemoryResidualWeight r p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun p _ _ => shortMemoryResidualWeight_nonneg r p)
    _ = (∑ f ∈ S.image Prod.fst,
          ((f : ℝ) + 1) ^ r * (2 : ℝ) ^ (-((1 / 192 : ℝ) * (f : ℝ)))) *
        (∑ g ∈ S.image Prod.snd, q ^ g) := by
      simp only [Finset.sum_product, shortMemoryResidualWeight, q,
        ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ K * B := mul_le_mul (hdegree _) (hs.sum_le_tsum _ (fun _ _ => by positivity))
      (Finset.sum_nonneg (fun _ _ => by positivity)) (le_of_lt hK)
    _ ≤ _ := by linarith

/-- A finite set of correlated assignments is dominated by the independent
vertex sums. This is where no entropy factor for intermediate scales is
introduced. -/
theorem shortMemory_residual_assignments_bound (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Type*) [Fintype V]
      (S : Finset (V → ℕ × ℕ)),
      (∑ p ∈ S, ∏ v, shortMemoryResidualWeight r (p v)) ≤ D ^ Fintype.card V := by
  obtain ⟨D, hD, hvertex⟩ := shortMemory_residual_vertex_sum_bound r
  refine ⟨D, hD, ?_⟩
  intro V _ S
  let labels : V → Finset (ℕ × ℕ) := fun v => S.image (fun p => p v)
  have hsubset : S ⊆ Fintype.piFinset labels := by
    intro p hp
    exact Fintype.mem_piFinset.mpr fun v => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  calc
    _ ≤ ∑ p ∈ Fintype.piFinset labels, ∏ v, shortMemoryResidualWeight r (p v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => shortMemoryResidualWeight_nonneg _ _))
    _ = ∏ v, ∑ p ∈ labels v, shortMemoryResidualWeight r p :=
      (Finset.prod_univ_sum labels _).symm
    _ ≤ ∏ _v : V, D := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg (fun _ _ => shortMemoryResidualWeight_nonneg _ _))
      (fun v _ => hvertex (labels v))
    _ = _ := by simp

/-- The whole strict-gap sum bounds the marked root-to-endpoint distance.
Any chosen subset of vertices can supply that distance; taking all vertices
only enlarges it. -/
theorem shortMemory_product_vertex_decay_bound
    {V : Type*} [Fintype V] (f g : V → ℕ) (d : ℕ)
    (hpath : d ≤ ∑ v, (g v + 1))
    (hf : ∀ v, Even (f v) ∧ 2 ≤ f v)
    {loss : ℝ} (hloss : loss ≤ 1 / 192) :
    (∏ v, shortMemoryVertexDecay loss (f v) (g v)) ≤
      (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) *
        ∏ v, (((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ g v *
          (2 : ℝ) ^ (-((1 / 192 : ℝ) * (f v : ℝ)))) := by
  calc
    _ ≤ ∏ v,
        (2 : ℝ) ^ (-(recursionDerivativeExponent * ((g v : ℝ) + 1))) *
          ((((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ g v) *
            (2 : ℝ) ^ (-((1 / 192 : ℝ) * (f v : ℝ)))) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by unfold shortMemoryVertexDecay; positivity)
      intro v _
      simpa only [mul_assoc] using shortMemory_vertex_decay_split
        (f v) (g v) (hf v).1 (hf v).2 hloss
    _ = (2 : ℝ) ^ (-(recursionDerivativeExponent *
          ∑ v, ((g v : ℝ) + 1))) *
        ∏ v, (((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ g v *
          (2 : ℝ) ^ (-((1 / 192 : ℝ) * (f v : ℝ)))) := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num)]
      congr 2
      simp [Finset.mul_sum, Finset.sum_neg_distrib]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hh : (d : ℝ) ≤ ∑ v, ((g v : ℝ) + 1) := by exact_mod_cast hpath
      have hα : 0 ≤ recursionDerivativeExponent := by
        unfold recursionDerivativeExponent; norm_num
      nlinarith

/-- Summing all correlated strict scale gaps and all even field degrees
costs only a constant per vertex and leaves the reserved marked decay.
This holds on arbitrary finite truncations, with no cutoff-dependent constant.
-/
theorem shortMemory_scale_degree_assignment_bound (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Type*) [Fintype V]
      (S : Finset (V → ℕ × ℕ)) (d : ℕ) (loss : ℝ), loss ≤ 1 / 192 →
      (∀ p ∈ S, d ≤ ∑ v, ((p v).2 + 1)) →
      (∀ p ∈ S, ∀ v, Even (p v).1 ∧ 2 ≤ (p v).1) →
      (∑ p ∈ S, ∏ v,
        (((p v).1 : ℝ) + 1) ^ r * shortMemoryVertexDecay loss (p v).1 (p v).2) ≤
        D ^ Fintype.card V *
          (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) := by
  obtain ⟨D, hD, hb⟩ := shortMemory_residual_assignments_bound r
  refine ⟨D, hD, ?_⟩
  intro V _ S d loss hloss hpath hf
  calc
    _ ≤ ∑ p ∈ S,
        (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) *
          ∏ v, shortMemoryResidualWeight r (p v) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.prod_mul_distrib]
      have h := mul_le_mul_of_nonneg_left
        (shortMemory_product_vertex_decay_bound (fun v => (p v).1)
          (fun v => (p v).2) d (hpath p hp) (hf p hp) hloss)
        (by positivity : 0 ≤ ∏ v, (((p v).1 : ℝ) + 1) ^ r)
      convert h using 1
      simp only [shortMemoryResidualWeight, Finset.prod_mul_distrib]
      ring
    _ = (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) *
        (∑ p ∈ S, ∏ v, shortMemoryResidualWeight r (p v)) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (D ^ _)]
      exact mul_le_mul_of_nonneg_left (hb V S) (by positivity)

end TiltedIsing.Impl.RG
