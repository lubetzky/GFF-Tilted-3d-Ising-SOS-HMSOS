-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFamily
public import TiltedIsing.Impl.RG.TruncatedExpectationVertexGrouping
import Mathlib.Tactic

/-! # Actual Gaussian partition moments

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: after the complete even vertices are grouped by blocks,
the actual masked Gaussian functional factors into the original marginal
moments. This module proves the integrated-algebra statement on arbitrary
families supported on their occurrence blocks. It does not identify the
ordered-partition cumulant with the Möbius projection.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The actual functional on a block-supported insertion depends only on
the covariance entries within that block, also at singular covariances. -/
theorem gaussianCovarianceFunctional_eq_of_supported {N : ℕ}
    (C D : Matrix (Fin N) (Fin N) ℂ) (S : Set (Fin N))
    (hCD : ∀ i ∈ S, ∀ j ∈ S, C i j = D i j)
    {F : Algebra N} (hF : F ∈ Submodule.span ℂ (gaussianColourWordsOn S)) :
    gaussianCovarianceFunctional C F = gaussianCovarianceFunctional D F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, s, b, w, hb, hw, rfl⟩ := hx
    by_cases hrs : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord]
      congr 1
      congr 1
      ext i j
      exact hCD (b i) (hb i) (w j) (hw j)
    · rw [gaussianCovarianceFunctional_unbalanced C b w hrs,
        gaussianCovarianceFunctional_unbalanced D b w hrs]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- Actual moments of arbitrary even complete integrated vertices factor
over arbitrary labelled partition blocks after replica masking. Field
labels are occurrence labels; repeated physical labels may subsequently
be identified by the proved colour-preserving naturality theorem.

The support premise describes which occurrence belongs to which vertex;
it is not a Gaussian factorization assumption. The full source theorem
also needs external-word assembly and the ordered-partition/Möbius identity. -/
theorem gaussianCovarianceFunctional_partition_moments_of_supported
    {V : Type*} [Fintype V] [LinearOrder V] {N k : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (vertex : Fin N → V)
    (r : V → ℕ) (v : (i : V) → Fin (r i) → GeneratorSpace N)
    (heven : ∀ i, Even (r i)) (f : V → Fin k)
    (hsupport : ∀ i, ExteriorAlgebra.ιMulti ℂ (r i) (v i) ∈
      Submodule.span ℂ (gaussianColourWordsOn {a | vertex a = i})) :
    gaussianCovarianceFunctional (gaussianBlockMatrix (f ∘ vertex) (f ∘ vertex) C)
      (((Finset.univ.sort (· ≤ ·)).map
        (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod) =
      (List.ofFn fun j : Fin k => gaussianCovarianceFunctional C
        ((((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod)).prod := by
  let X := fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)
  let S := fun j : Fin k => {a : Fin N | f (vertex a) = j}
  let Y := fun j : Fin k =>
    ((((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map X).prod)
  let D := gaussianBlockMatrix (f ∘ vertex) (f ∘ vertex) C
  have hY (j : Fin k) : Y j ∈ Submodule.span ℂ (gaussianColourWordsOn (S j)) := by
    apply gaussianColourWordsOn_list_prod
    intro i hi
    have hi0 : i ∈ Finset.univ.filter (fun i => f i = j) := by simpa using hi
    have hi' : f i = j := (Finset.mem_filter.mp hi0).2
    apply Submodule.span_mono (gaussianColourWordsOn_mono (S := {a | vertex a = i}) _) (hsupport i)
    intro a ha
    change f (vertex a) = j
    rw [ha, hi']
  have hcross : (List.ofFn (fun j : Fin k => j)).Pairwise
      (fun i j => ∀ a ∈ S i, ∀ b ∈ S j, D a b = 0 ∧ D b a = 0) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij a ha b hb
    have hne : f (vertex a) ≠ f (vertex b) := by
      change f (vertex a) = i at ha
      change f (vertex b) = j at hb
      rw [ha, hb]
      exact ne_of_lt hij
    simp [D, gaussianBlockMatrix, hne, Ne.symm hne]
  have hfac := gaussianCovarianceFunctional_independent_family D S Y
    (List.ofFn (fun j : Fin k => j)) (fun j _ => hY j) hcross
  simp only [List.map_ofFn, Function.comp_def] at hfac
  have hgroup := completeEvenVertex_partition_product r v heven f
  change gaussianCovarianceFunctional D _ = _
  rw [← hgroup]
  change gaussianCovarianceFunctional D (List.ofFn Y).prod = _
  rw [hfac]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  exact gaussianCovarianceFunctional_eq_of_supported D C (S j) (by
    intro a ha b hb
    change f (vertex a) = j at ha
    change f (vertex b) = j at hb
    simp [D, gaussianBlockMatrix, Function.comp_def, ha, hb]) (hY j)

end TiltedIsing.Impl.RG
