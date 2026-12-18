-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusDistance
import Mathlib.Tactic

/-! # Quotient distance for spatial coefficient weights

The displacement uses the minimum Euclidean lift. Labels at the same
position can still be distinct field occurrences (Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private def latticeComplex (x : ℤ × ℤ) : ℂ := ⟨x.1, x.2⟩

private theorem latticeComplex_norm (x : ℤ × ℤ) :
    ‖latticeComplex x‖ = momentumNorm (x.1, x.2) := by
  simp [latticeComplex, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]

/-- Add optimal lifts before minimizing in the resulting quotient class. -/
theorem torusFirstTrees_quotientDistance_add_le
    (Γ : AddSubgroup (ℤ × ℤ)) (p q : (ℤ × ℤ) ⧸ Γ) :
    infraredTorusDistance Γ (p + q) ≤ infraredTorusDistance Γ p + infraredTorusDistance Γ q := by
  obtain ⟨x, hx, hdx⟩ := infraredTorusDistance_attained Γ p
  obtain ⟨y, hy, hdy⟩ := infraredTorusDistance_attained Γ q
  rw [hdx, hdy, ← hx, ← hy, ← QuotientAddGroup.mk_add]
  apply (infraredTorusDistance_le_lift Γ (x + y)).trans
  simp only [← latticeComplex_norm]
  have he : latticeComplex (x + y) = latticeComplex x + latticeComplex y := by
    apply Complex.ext <;> simp [latticeComplex]
  rw [he]
  exact norm_add_le _ _

/-- Reversing a quotient displacement preserves its minimal radius. -/
theorem torusFirstTrees_quotientDistance_neg
    (Γ : AddSubgroup (ℤ × ℤ)) (p : (ℤ × ℤ) ⧸ Γ) :
    infraredTorusDistance Γ (-p) = infraredTorusDistance Γ p := by
  have h (q : (ℤ × ℤ) ⧸ Γ) : infraredTorusDistance Γ (-q) ≤ infraredTorusDistance Γ q := by
    obtain ⟨x, hx, hdx⟩ := infraredTorusDistance_attained Γ q
    rw [hdx, ← hx, ← QuotientAddGroup.mk_neg]
    apply (infraredTorusDistance_le_lift Γ (-x)).trans
    simp [momentumNorm]
  exact le_antisymm (h p) (by simpa using h (-p))

/-- Stretched cost of a torus edge, using the source's square-root distance. -/
noncomputable def torusFirstTreesQuotientEdgeCost
    (Γ : AddSubgroup (ℤ × ℤ)) (p q : (ℤ × ℤ) ⧸ Γ) : ℝ :=
  Real.sqrt (1 + infraredTorusDistance Γ (p - q))

theorem torusFirstTrees_quotientEdgeCost_comm
    (Γ : AddSubgroup (ℤ × ℤ)) (p q : (ℤ × ℤ) ⧸ Γ) :
    torusFirstTreesQuotientEdgeCost Γ p q = torusFirstTreesQuotientEdgeCost Γ q p := by
  unfold torusFirstTreesQuotientEdgeCost
  rw [← neg_sub, torusFirstTrees_quotientDistance_neg]

/-- A quotient shortcut is bounded by the sum of the two original costs. -/
theorem torusFirstTrees_quotientEdgeCost_triangle
    (Γ : AddSubgroup (ℤ × ℤ)) (p q r : (ℤ × ℤ) ⧸ Γ) :
    torusFirstTreesQuotientEdgeCost Γ p r ≤
      torusFirstTreesQuotientEdgeCost Γ p q + torusFirstTreesQuotientEdgeCost Γ q r := by
  let d₁ := infraredTorusDistance Γ (p - q)
  let d₂ := infraredTorusDistance Γ (q - r)
  let d₃ := infraredTorusDistance Γ (p - r)
  have ht : d₃ ≤ d₁ + d₂ := by
    have h := torusFirstTrees_quotientDistance_add_le Γ (p - q) (q - r)
    rwa [sub_add_sub_cancel] at h
  have hn₁ : 0 ≤ d₁ := infraredTorusDistance_nonneg _ _
  have hn₂ : 0 ≤ d₂ := infraredTorusDistance_nonneg _ _
  have hn₃ : 0 ≤ d₃ := infraredTorusDistance_nonneg _ _
  change √(1 + d₃) ≤ √(1 + d₁) + √(1 + d₂)
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + d₁ by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + d₂ by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + d₃ by positivity),
    Real.sqrt_nonneg (1 + d₃),
    mul_nonneg (Real.sqrt_nonneg (1 + d₁)) (Real.sqrt_nonneg (1 + d₂))]

/-- A labelled support tree uses the quotient displacement on each edge. -/
noncomputable def torusFirstTreesQuotientTreeCost {X : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X)
    (T : SimpleGraph {x // x ∈ S}) : ℝ :=
  ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun v w : {x // x ∈ S} =>
      torusFirstTreesQuotientEdgeCost Γ (position v.val) (position w.val),
      fun v w => torusFirstTrees_quotientEdgeCost_comm Γ (position v.val) (position w.val)⟩ e

/-- The spatial length in the rooted torus kernel norm is the minimum
over spanning-tree costs in the quotient. -/
noncomputable def torusFirstTreesQuotientTreeLength {X : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X) : ℝ :=
  sInf {r : ℝ | ∃ T : SimpleGraph {x // x ∈ S},
    T.IsTree ∧ r = torusFirstTreesQuotientTreeCost Γ position S T}

/-- Any actual spanning tree gives an upper bound for the source length. -/
theorem torusFirstTrees_quotientTreeLength_le_cost {X : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X)
    (T : SimpleGraph {x // x ∈ S}) (hT : T.IsTree) :
    torusFirstTreesQuotientTreeLength Γ position S ≤
      torusFirstTreesQuotientTreeCost Γ position S T := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨U, _, rfl⟩
    apply Finset.sum_nonneg
    intro e _
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  · exact ⟨T, hT, rfl⟩

end TiltedIsing.Impl.RG
