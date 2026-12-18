-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PolymerTreeBudget
public import TiltedIsing.Impl.Ising.PolymerTreeBudgetProof

import Mathlib.Tactic

/-!
# Ising contour counting and the internal KP criterion

These statements formalize the contour-counting and activity estimates in
§6.6.1 [`sec:ising-bubbles`]. They use the finite tilted-cylinder contour carrier from
eq. (6.3) [`eq:ising-contour-filling-weight`]; no cluster-expansion theorem is assumed here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

noncomputable section

/-- Contours of a specified area whose plaquette support contains a chosen quotient plaquette.
The support is the source contour carrier on the finite tilted cylinder
(§6.6.1 [`sec:ising-bubbles`]). -/
def contoursTouchingPlaquetteAtArea (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (m : ℕ) :
    Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter fun γ =>
    q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ ∧
      contourArea n Θ₁ Θ₂ M γ = m

/-- The number of contours of area `m` through a fixed plaquette is bounded by the rooted
plaquette-animal count. This is the contour-specific form of the lattice-animal estimate used
at §6.6.1 [`sec:ising-bubbles`]. -/
theorem isingContours_touchingPlaquette_count (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (m : ℕ) :
    (contoursTouchingPlaquetteAtArea n Θ₁ Θ₂ M q m).card ≤ 324 ^ m := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let G := cylinderPlaquetteGraph n Θ₁ Θ₂
  let target := TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets G q m
  let s := contoursTouchingPlaquetteAtArea n Θ₁ Θ₂ M q m
  let f : IsingContour n Θ₁ Θ₂ M → Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
    contourPlaquetteSupport n Θ₁ Θ₂ M
  have hmaps : ∀ γ ∈ s, f γ ∈ target := by
    intro γ hγ
    have hγ' : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ ∧
        contourArea n Θ₁ Θ₂ M γ = m := by
      simpa [s, contoursTouchingPlaquetteAtArea] using hγ
    rcases hγ' with ⟨hq, hm⟩
    change (f γ).card = m ∧ q ∈ f γ ∧
      (G.induce ((f γ : Finset _) : Set _)).Connected
    refine ⟨?_, hq, ?_⟩
    · rw [contourPlaquetteSupport_card]
      exact hm
    · simpa [f] using (contourPlaquetteSupport_connected n Θ₁ Θ₂ M γ).2
  have hinj : Set.InjOn f (s : Set (IsingContour n Θ₁ Θ₂ M)) := by
    intro γ hγ γ' hγ' hsame
    exact contourPlaquetteSupport_injective n Θ₁ Θ₂ M hsame
  haveI : SimpleGraph.LocallyFinite G := fun q =>
    (cylinderPlaquetteNeighborSet_finite_card_le q).1.fintype
  haveI : DecidableRel G.Adj := Classical.decRel _
  have htargetFinite : target.Finite :=
    TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets_finite G q m
  have hcount : (s : Set (IsingContour n Θ₁ Θ₂ M)).ncard ≤ target.ncard :=
    Set.ncard_le_ncard_of_injOn f (by
      intro γ hγ
      exact hmaps γ hγ) hinj htargetFinite
  have htargetCount : target.ncard ≤ 18 ^ (2 * (m - 1)) := by
    exact cylinderPlaquetteRootedConnectedSetCount n Θ₁ Θ₂ q m
  have hrooted : s.card ≤ 18 ^ (2 * (m - 1)) := by
    simpa [s, target] using hcount.trans htargetCount
  calc
    (contoursTouchingPlaquetteAtArea n Θ₁ Θ₂ M q m).card ≤
        18 ^ (2 * (m - 1)) := hrooted
    _ = (18 ^ 2) ^ (m - 1) := by rw [← pow_mul]
    _ ≤ (18 ^ 2) ^ m := by
      gcongr
      exact Nat.sub_le m 1
    _ = 324 ^ m := by norm_num

/-- The source contour activity `w(γ)=exp(-3β|γ|/4)` and size `a(γ)=|γ|`
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def isingPolymerWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℝ :=
  Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M γ : ℝ))

/-- The source size function `a(γ)=|γ|` (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def isingPolymerSize (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℝ := contourArea n Θ₁ Θ₂ M γ

/-- The Ising contour activities satisfy the Kotecký–Preiss criterion for all sufficiently large
inverse temperatures, uniformly in the finite quotient cylinder. This is the source display
the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`], §6.6.1 [`sec:ising-bubbles`], with the nonnegative activity written as its
absolute value. The proof uses the internal animal count and does not assume either
cluster-expansion input. -/
theorem isingContour_KPCriterion :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M),
        (∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
          |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ)) ≤
          isingPolymerSize n Θ₁ Θ₂ M γ := by
  rcases ising_polymer_tree_budget with ⟨β₀, hβ₀, hbudget⟩
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M γ
  simpa [isingPolymerWeight, isingPolymerSize,
    abs_of_nonneg (Real.exp_nonneg _)] using hbudget β hβ n Θ₁ Θ₂ M γ

/-- On every finite tilted cylinder, the contour activity multiplied by `exp(a(γ))` is summable.
This is the finite-quotient summability clause at §6.6.1 [`sec:ising-bubbles`];
finiteness follows from eq. (6.3) [`eq:ising-contour-filling-weight`] and `isingContours_finite`. -/
theorem isingContour_weightedActivity_summable (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    Summable (fun γ : IsingContour n Θ₁ Θ₂ M =>
      |isingPolymerWeight β n Θ₁ Θ₂ M γ| *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ)) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  exact Summable.of_finite

end

end TiltedIsing.Impl.Ising

