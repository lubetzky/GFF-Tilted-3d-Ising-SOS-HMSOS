-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
import Mathlib.Tactic

/-! # Covariance of an individual signed BBF history under lift changes -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem completeVertexSigns_eq_one
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (ha : ∀ v, Even (a.words v).length) (γ : V → ℤ × ℤ) :
    (∏ j, referenceDensityTorusImageSign (γ (a.owner j))) = 1 := by
  classical
  let F (j : Fin N) := referenceDensityTorusImageSign (γ (a.owner j))
  change (∏ j, F j) = 1
  rw [Fin.prod_univ_def, ← (a.partition.map F).prod_eq, List.map_flatten,
    List.prod_flatten, List.map_map]
  apply List.prod_eq_one
  intro u hu
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
  change ((a.words v).map F).prod = 1
  have hword : ((a.words v).map F).prod =
      (referenceDensityTorusImageSign (γ v)) ^ (a.words v).length := by
    rw [← show ((a.words v).map F).length = (a.words v).length from List.length_map F]
    apply List.prod_eq_pow_length
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    simp only [F, a.support v j hj]
  obtain ⟨k, hk⟩ := ha v
  rw [hword, hk, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]

/-- Moving a complete even input block by a period preserves the signed
history once the output carries the retained-field sign. This includes
independent, configuration-dependent shifts of all input vertices. -/
theorem referencePlanar_torusHistory_add_vertex_images_of_even
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (γ : V → ℤ × ℤ) :
    let A (i : Fin q) := γ (a.blackVertex i)
    let B (j : Fin q) := γ (a.whiteVertex j)
    let E := ∏ j : Fin n, referenceDensityTorusImageSign (γ (a.owner (Fin.natAdd (q+q) j)))
    let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ x y
    let D := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => x i + (L * ((A i).1 : ℝ), L * ((A i).2 : ℝ)))
      (fun j => y j + (L * ((B j).1 : ℝ), L * ((B j).2 : ℝ)))
    E * referenceUV_markedDensity a id id e D u S H = referenceUV_markedDensity a id id e C u S H := by
  intro A B E C D
  have h := referenceUV_markedDensity_add_images a e u S H L hL M h N χ ψ x y A B
  change referenceUV_markedDensity a id id e D u S H =
    ((∏ i, referenceDensityTorusImageSign (A i)) * ∏ j, referenceDensityTorusImageSign (B j)) *
      referenceUV_markedDensity a id id e C u S H at h
  rw [h, ← mul_assoc]
  suffices hcancel : E * ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ j, referenceDensityTorusImageSign (B j)) = 1 by rw [hcancel, one_mul]
  have hsign := completeVertexSigns_eq_one a ha γ
  rw [Fin.prod_univ_add, Fin.prod_univ_add (a := q) (b := q)] at hsign
  rw [mul_comm E]
  exact hsign

/-- A wrapped output test paired with a signed history is unchanged by
independent period shifts of the input vertices. The input and output
signs cancel before testing the common quotient position. -/
theorem referencePlanar_torusHistory_wrappedTest_add_vertex_images_of_even
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (γ : V → ℤ × ℤ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (σ : Fin q' → ℤ × ℤ)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) :
    let A (i : Fin q) := γ (a.blackVertex i)
    let B (i : Fin q) := γ (a.whiteVertex i)
    let τ := Sum.elim (fun i : Fin n => γ (a.owner (Fin.natAdd (q+q) i))) σ
    let out' := fun i => out i + referenceUV_imageDisplacement L (τ i)
    let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ x y
    let D := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => x i + (L * ((A i).1 : ℝ), L * ((A i).2 : ℝ)))
      (fun i => y i + (L * ((B i).1 : ℝ), L * ((B i).2 : ℝ)))
    let test := fun v => referenceUV_liftSign (referenceUV_wrapImages L j v) *
      F (referenceUV_wrapReanchor L j v)
    test out' * referenceUV_markedDensity a id id e D u S H =
      test out * referenceUV_markedDensity a id id e C u S H := by
  intro A B τ out' C D test
  have h := referencePlanar_torusHistory_add_vertex_images_of_even a ha e u S H L hL M h N χ ψ x y γ
  change referenceUV_liftSign τ * referenceUV_markedDensity a id id e D u S H =
    referenceUV_markedDensity a id id e C u S H at h
  have hpos := referenceUV_wrapReanchor_add_images L j out 0 τ
  have hsign := referenceUV_wrapSign_add_images_of_even L hn j out 0 τ
  simp only [add_zero] at hpos hsign
  change referenceUV_wrapReanchor L j out' = referenceUV_wrapReanchor L j out at hpos
  change referenceUV_liftSign (referenceUV_wrapImages L j out') =
    referenceUV_liftSign τ * referenceUV_liftSign (referenceUV_wrapImages L j out) at hsign
  dsimp only [test]
  rw [hpos, hsign]
  calc
    _ = (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
        (referenceUV_liftSign τ * referenceUV_markedDensity a id id e D u S H) := by ring
    _ = _ := by rw [h]

/-- In a wrapped test of a complete even history, one can substitute the
coherent translations for the original Haar representatives using only
their equality in the quotient. -/
theorem referencePlanar_torusHistory_wrappedTest_eq_of_quotientTranslations
    {V : Type*} [Fintype V] [LinearOrder V] {q n q' d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (Z Z' : V → ℝ × ℝ)
    (hZ : ∀ v, referenceUV_toSquareTorus L (Z' v) = referenceUV_toSquareTorus L (Z v)) :
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let pair (z : V → ℝ × ℝ) :=
      let v := fun i => out i + z (owner i)
      let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun j => y j + z (a.whiteVertex j))
      (referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v)) *
        referenceUV_markedDensity a id id e C u S H
    pair Z' = pair Z := by
  intro owner pair
  let γ (v : V) := referenceUV_liftImageIndex L (Z v) (Z' v)
  have himage (v : V) : Z' v = Z v + referenceUV_imageDisplacement L (γ v) :=
    referenceUV_add_image_of_quotient_eq L (Z v) (Z' v) (hZ v)
  have hx := referencePlanar_torusHistory_wrappedTest_add_vertex_images_of_even a ha hn e u S H
    L hL M h N χ ψ (fun i => x i + Z (a.blackVertex i)) (fun k => y k + Z (a.whiteVertex k)) γ
    j (fun i => out i + Z (owner i)) (γ ∘ own) F
  let τ := Sum.elim (fun i : Fin n => γ (a.owner (Fin.natAdd (q+q) i))) (γ ∘ own)
  have hτ (i : Fin n ⊕ Fin q') : τ i = γ (owner i) := by cases i <;> rfl
  have hpos (i : Fin n ⊕ Fin q') :
      (out i + Z (owner i)) + referenceUV_imageDisplacement L (τ i) = out i + Z' (owner i) := by
    rw [hτ, add_assoc, ← himage]
  have hshift (v : V) (w : ℝ × ℝ) :
      (w + Z v) + (L * ((γ v).1 : ℝ), L * ((γ v).2 : ℝ)) = w + Z' v := by
    change (w + Z v) + referenceUV_imageDisplacement L (γ v) = _
    rw [add_assoc, ← himage]
  let test (v : (Fin n ⊕ Fin q') → ℝ × ℝ) := referenceUV_liftSign (referenceUV_wrapImages L j v) *
    F (referenceUV_wrapReanchor L j v)
  change test (fun i => (out i + Z (owner i)) + referenceUV_imageDisplacement L (τ i)) *
    referenceUV_markedDensity a id id e (referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => (x i + Z (a.blackVertex i)) +
        (L * ((γ (a.blackVertex i)).1 : ℝ), L * ((γ (a.blackVertex i)).2 : ℝ)))
      (fun i => (y i + Z (a.whiteVertex i)) +
        (L * ((γ (a.whiteVertex i)).1 : ℝ), L * ((γ (a.whiteVertex i)).2 : ℝ)))) u S H =
    pair Z at hx
  simp_rw [hpos, hshift] at hx
  exact hx

end TiltedIsing.Impl.RG
