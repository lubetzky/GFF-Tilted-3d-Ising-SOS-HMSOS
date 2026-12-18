-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3GreenDecay

import Mathlib.Tactic

/-!
# Step (4): factorization of the pattern values under distant translations

The determinantal value `squareTorusPatternDeterminant w b u` of a pattern is invariant under a
common translation of `b` and `u` (the plane edge weight and the plane inverse kernel depend on
differences only). By the Riemann–Lebesgue decay of the free Green kernel
(`tendsto_freeGreenKernel_cofinite`), the off-diagonal blocks of the determinant of the
concatenation of a pattern with a translate of another pattern tend to zero as the translation
leaves every finite set, whence the value tends to the product of the two values
(`tendsto_squareTorusPatternDeterminant_append`). The module also reduces an arbitrary plane
cylinder, with white and black constraints, to an empty set or a black pattern cylinder with
injective base points (`exists_blackPattern_of_cylinder`, via the lozenge-neighbor identity
`PeriodicHoneycombMatching.choice_neighbor_iff`), and records the pattern-set algebra for
concatenations used in the variance inequality of step (5).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-! ### Translation invariance -/

/-- The plane edge weight depends on the difference of the endpoints only. -/
theorem planeEdgeWeight_translate (w : LiquidHoneycombWeights) (p q t : HexCoord) :
    planeEdgeWeight w (p + t) (q + t) = planeEdgeWeight w p q := by
  unfold planeEdgeWeight
  simp only [add_sub_right_comm, add_right_comm _ t, add_left_inj]

/-- The plane inverse kernel depends on the difference of the endpoints only. -/
theorem planeInverseKernel_translate (w : LiquidHoneycombWeights) (q p t : HexCoord) :
    planeInverseKernel w (q + t) (p + t) = planeInverseKernel w q p := by
  unfold planeInverseKernel
  congr 1
  ext <;> simp

/-- The determinantal value of a pattern is invariant under a common translation. -/
theorem squareTorusPatternDeterminant_translate (w : LiquidHoneycombWeights) {k : ℕ}
    (b u : Fin k → HexCoord) (t : HexCoord) :
    squareTorusPatternDeterminant w (fun i => b i + t) (fun i => u i + t) =
      squareTorusPatternDeterminant w b u := by
  unfold squareTorusPatternDeterminant
  simp only [planeEdgeWeight_translate, planeInverseKernel_translate]

/-! ### Decay of the inverse kernel -/

/-- The plane inverse kernel tends to zero when the first argument is translated to infinity. -/
theorem tendsto_planeInverseKernel_add_left (w : LiquidHoneycombWeights) (q p : HexCoord) :
    Tendsto (fun t : HexCoord => planeInverseKernel w (q + t) p) cofinite (𝓝 0) := by
  have hinj : Function.Injective
      (fun t : HexCoord => (((q + t).1 - p.1, p.2 - (q + t).2) : ℤ × ℤ)) := by
    intro t t' h
    simp only [Prod.mk.injEq, Prod.fst_add, Prod.snd_add] at h
    ext <;> omega
  exact (tendsto_freeGreenKernel_cofinite w).comp hinj.tendsto_cofinite

/-- The plane inverse kernel tends to zero when the second argument is translated to infinity. -/
theorem tendsto_planeInverseKernel_add_right (w : LiquidHoneycombWeights) (q p : HexCoord) :
    Tendsto (fun t : HexCoord => planeInverseKernel w q (p + t)) cofinite (𝓝 0) := by
  have hinj : Function.Injective
      (fun t : HexCoord => ((q.1 - (p + t).1, (p + t).2 - q.2) : ℤ × ℤ)) := by
    intro t t' h
    simp only [Prod.mk.injEq, Prod.fst_add, Prod.snd_add] at h
    ext <;> omega
  exact (tendsto_freeGreenKernel_cofinite w).comp hinj.tendsto_cofinite

/-! ### Two-pattern factorization -/

/-- **Factorization under distant translations.** The determinantal value of the concatenation
of a pattern with a translate of a second pattern tends, as the translation leaves every finite
set, to the product of the two values. -/
theorem tendsto_squareTorusPatternDeterminant_append (w : LiquidHoneycombWeights) {k₁ k₂ : ℕ}
    (b₁ u₁ : Fin k₁ → HexCoord) (b₂ u₂ : Fin k₂ → HexCoord) :
    Tendsto (fun t : HexCoord => squareTorusPatternDeterminant w
        (Fin.append b₁ fun i => b₂ i + t) (Fin.append u₁ fun i => u₂ i + t))
      cofinite
      (𝓝 (squareTorusPatternDeterminant w b₁ u₁ * squareTorusPatternDeterminant w b₂ u₂)) := by
  set A₁ : Matrix (Fin k₁) (Fin k₁) ℂ := Matrix.of fun i j => planeInverseKernel w (u₁ j) (b₁ i)
    with hA₁
  set A₂ : Matrix (Fin k₂) (Fin k₂) ℂ := Matrix.of fun i j => planeInverseKernel w (u₂ j) (b₂ i)
    with hA₂
  set M : HexCoord → Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ := fun t =>
    Matrix.of fun i j => planeInverseKernel w (Fin.append u₁ (fun i => u₂ i + t) j)
      (Fin.append b₁ (fun i => b₂ i + t) i) with hM
  set M₀ : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂) with hM₀
  have hlim : Tendsto M cofinite (𝓝 M₀) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hM, hM₀, Matrix.of_apply, Fin.append_left, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁,
        hA₁]
      exact tendsto_const_nhds
    · simp only [hM, hM₀, Matrix.of_apply, Fin.append_left, Fin.append_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact tendsto_planeInverseKernel_add_left w _ _
    · simp only [hM, hM₀, Matrix.of_apply, Fin.append_left, Fin.append_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact tendsto_planeInverseKernel_add_right w _ _
    · simp only [hM, hM₀, Matrix.of_apply, Fin.append_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂,
        planeInverseKernel_translate, hA₂]
      exact tendsto_const_nhds
  have hdet : Tendsto (fun t => Matrix.det (M t)) cofinite (𝓝 (Matrix.det M₀)) :=
    ((continuous_id.matrix_det).tendsto _).comp hlim
  have hdet₀ : Matrix.det M₀ = Matrix.det A₁ * Matrix.det A₂ := by
    rw [hM₀, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  have hprod : ∀ t : HexCoord, (∏ i, (planeEdgeWeight w
        (Fin.append b₁ (fun i => b₂ i + t) i) (Fin.append u₁ (fun i => u₂ i + t) i) : ℂ)) =
      (∏ i, (planeEdgeWeight w (b₁ i) (u₁ i) : ℂ)) *
        ∏ i, (planeEdgeWeight w (b₂ i) (u₂ i) : ℂ) := by
    intro t
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, planeEdgeWeight_translate]
  have h := hdet.const_mul ((∏ i, (planeEdgeWeight w (b₁ i) (u₁ i) : ℂ)) *
    ∏ i, (planeEdgeWeight w (b₂ i) (u₂ i) : ℂ))
  unfold squareTorusPatternDeterminant
  simp only [hprod]
  rw [hdet₀] at h
  convert h using 2
  ring

/-! ### Pattern-set algebra for concatenations -/

/-- The torus pattern set of a concatenation is the intersection of the two pattern sets. -/
theorem squareTorusPatternSet_append (n : ℕ) {k₁ k₂ : ℕ} (b₁ : Fin k₁ → HexCoord)
    (o₁ : Fin k₁ → Fin 3) (b₂ : Fin k₂ → HexCoord) (o₂ : Fin k₂ → Fin 3) :
    squareTorusPatternSet n (Fin.append b₁ b₂) (Fin.append o₁ o₂) =
      squareTorusPatternSet n b₁ o₁ ∩ squareTorusPatternSet n b₂ o₂ := by
  ext M
  simp only [squareTorusPatternSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Fin.forall_fin_add, Fin.append_left, Fin.append_right]

/-- The concatenation of two injective families with disjoint ranges is injective. -/
theorem injective_append_of_disjoint {k₁ k₂ : ℕ} {b₁ : Fin k₁ → HexCoord}
    {b₂ : Fin k₂ → HexCoord} (h₁ : Function.Injective b₁) (h₂ : Function.Injective b₂)
    (hd : ∀ i j, b₁ i ≠ b₂ j) : Function.Injective (Fin.append b₁ b₂) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro hij <;> simp only [Fin.append_left, Fin.append_right] at hij
  · rw [h₁ hij]
  · exact absurd hij (hd _ _)
  · exact absurd hij.symm (hd _ _)
  · rw [h₂ hij]

/-- For all but finitely many translations `t`, the translate `b₂ + t` is disjoint from `b₁`. -/
theorem eventually_disjoint_translate {k₁ k₂ : ℕ} (b₁ : Fin k₁ → HexCoord)
    (b₂ : Fin k₂ → HexCoord) :
    ∀ᶠ t in (cofinite : Filter HexCoord), ∀ i j, b₁ i ≠ b₂ j + t := by
  rw [eventually_cofinite]
  have hfin : (Set.range fun p : Fin k₁ × Fin k₂ => b₁ p.1 - b₂ p.2).Finite :=
    Set.finite_range _
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at ht
  obtain ⟨i, j, hij⟩ := ht
  exact ⟨(i, j), by simp [hij]⟩

/-! ### White-to-black reduction of plane cylinders -/

/-- The black constraint equivalent to the constraint `M v = i`: a black vertex keeps its own
coordinate, a white vertex is replaced by its lozenge neighbor in direction `i`, which is black. -/
def blackConstraint (v : HexVertex) (i : Fin 3) : HexCoord × Fin 3 :=
  if v.2 then (v.1, i) else ((lozengeNeighbor v i).1, i)

theorem blackConstraint_snd (v : HexVertex) (i : Fin 3) : (blackConstraint v i).2 = i := by
  unfold blackConstraint
  split_ifs <;> rfl

/-- The orientation of a matching at `v` is `i` exactly when its orientation at the black vertex
of `blackConstraint v i` is `i`. For a white `v` this is
`PeriodicHoneycombMatching.choice_neighbor_iff`. -/
theorem matching_val_eq_iff_blackConstraint (M : PlaneHoneycombMatching) (v : HexVertex)
    (i : Fin 3) :
    M.val v = i ↔ M.val (blackVertex (blackConstraint v i).1) = i := by
  rcases v with ⟨p, c⟩
  cases c
  · have hb : blackVertex (blackConstraint (p, false) i).1 = lozengeNeighbor (p, false) i := by
      simp [blackConstraint, lozengeNeighbor, blackVertex]
    rw [hb]
    exact (M.choice_neighbor_iff (p, false) i).symm
  · simp [blackConstraint, blackVertex]

/-- **White-to-black reduction.** Every finite plane cylinder, with white and black constraints,
is either empty or equal to the cylinder of a black pattern with injective base points: repeated
compatible black assignments are collapsed and an inconsistent family of assignments has empty
cylinder. -/
theorem exists_blackPattern_of_cylinder (S : Finset HexVertex) (η : S → Fin 3) :
    (∀ M : PlaneHoneycombMatching, ¬ ∀ v : S, M.val v.1 = η v) ∨
      ∃ (k : ℕ) (b : Fin k → HexCoord) (o : Fin k → Fin 3), Function.Injective b ∧
        ∀ M : PlaneHoneycombMatching,
          (∀ v : S, M.val v.1 = η v) ↔ ∀ i, M.val (blackVertex (b i)) = o i := by
  set Φ : Finset (HexCoord × Fin 3) :=
    Finset.univ.image (fun v : S => blackConstraint v.1 (η v)) with hΦ
  have hΦmem : ∀ x, x ∈ Φ ↔ ∃ v : S, blackConstraint v.1 (η v) = x := by
    intro x
    simp [hΦ]
  have hcyl : ∀ M : PlaneHoneycombMatching,
      (∀ v : S, M.val v.1 = η v) ↔ ∀ x ∈ Φ, M.val (blackVertex x.1) = x.2 := by
    intro M
    constructor
    · intro h x hx
      obtain ⟨v, rfl⟩ := (hΦmem x).mp hx
      rw [blackConstraint_snd]
      exact (matching_val_eq_iff_blackConstraint M v.1 (η v)).mp (h v)
    · intro h v
      have := h _ ((hΦmem _).mpr ⟨v, rfl⟩)
      rw [blackConstraint_snd] at this
      exact (matching_val_eq_iff_blackConstraint M v.1 (η v)).mpr this
  by_cases hcons : ∀ x ∈ Φ, ∀ y ∈ Φ, x.1 = y.1 → x.2 = y.2
  · right
    refine ⟨Φ.card, fun i => ((Φ.equivFin.symm i : Φ) : HexCoord × Fin 3).1,
      fun i => ((Φ.equivFin.symm i : Φ) : HexCoord × Fin 3).2, ?_, ?_⟩
    · intro i j hij
      have h2 := hcons _ (Φ.equivFin.symm i).2 _ (Φ.equivFin.symm j).2 hij
      have h3 : (Φ.equivFin.symm i : Φ) = Φ.equivFin.symm j :=
        Subtype.ext (Prod.ext hij h2)
      exact Φ.equivFin.symm.injective h3
    · intro M
      rw [hcyl M]
      constructor
      · intro h i
        exact h _ (Φ.equivFin.symm i).2
      · intro h x hx
        have := h (Φ.equivFin ⟨x, hx⟩)
        simpa using this
  · left
    intro M hM
    apply hcons
    intro x hx y hy hxy
    have h1 := (hcyl M).mp hM x hx
    have h2 := (hcyl M).mp hM y hy
    rw [← h1, ← h2, hxy]

/-- **Torus cylinder probabilities after the white-to-black reduction.** For every finite set
`S` of triangles and orientations `η` on it, either the free torus probability of the cylinder
vanishes for all `n`, or it is, for all `n`, the `P`-mass of the pattern set of a black pattern
with injective base points `b` and orientations `o` that do not depend on `n`. -/
theorem freeSquareTorusMeasure_cylinder_toReal_cases (w : LiquidHoneycombWeights)
    (S : Finset HexVertex) (η : S → Fin 3) :
    (∀ n : ℕ, (freeSquareTorusMeasure n w {M | ∀ v : S, M.val v.1 = η v}).toReal = 0) ∨
      ∃ (k : ℕ) (b : Fin k → HexCoord) (o : Fin k → Fin 3), Function.Injective b ∧
        ∀ n : ℕ, (freeSquareTorusMeasure n w {M | ∀ v : S, M.val v.1 = η v}).toReal =
          ∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal := by
  rcases exists_blackPattern_of_cylinder S η with h | ⟨k, b, o, hb, h⟩
  · left
    intro n
    have : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.1 = η v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun M hM => h M hM
    rw [this]
    simp
  · right
    refine ⟨k, b, o, hb, fun n => ?_⟩
    have : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.1 = η v} =
        {M | ∀ i, M.val (blackVertex (b i)) = o i} := Set.ext fun M => h M
    rw [this]
    exact freeSquareTorusMeasure_cylinder_toReal_eq_patternSet n w b o

end TiltedIsing.Impl.Dimers

end
