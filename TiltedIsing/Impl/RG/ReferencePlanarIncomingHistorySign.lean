-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Incoming periodization signs for a tested history -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The character of a tested torus history under independent incoming
slot shifts is the product over the complete fermion word. Integrated
slots contribute through the covariance. Retained slots contribute
through the signed wrapped test. The equality holds after integrating
over the vertex translations and also for a pinned root. -/
theorem referencePlanar_torusHistory_integral_add_slot_images_of_even
    {V Y : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Y]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily V (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → V)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (γ : Fin (q+q+n) → ℤ × ℤ) (γsource : Fin q' → ℤ × ℤ)
    (μ : Measure Y) (Z : Y → V → ℝ × ℝ) :
    let A (i : Fin q) := γ (Fin.castAdd n (Fin.castAdd q i))
    let B (i : Fin q) := γ (Fin.castAdd n (Fin.natAdd q i))
    let E := Sum.elim (fun i : Fin n => γ (Fin.natAdd (q+q) i)) γsource
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let tested (x' y' : Fin q → ℝ × ℝ) (out' : (Fin n ⊕ Fin q') → ℝ × ℝ) (z : V → ℝ × ℝ) :=
      let o := fun i => out' i + z (owner i)
      let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => x' i + z (a.blackVertex i)) (fun i => y' i + z (a.whiteVertex i))
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e C u S H
    (∫ t, tested (fun i => x i + referenceUV_imageDisplacement L (A i))
        (fun i => y i + referenceUV_imageDisplacement L (B i))
        (fun i => out i + referenceUV_imageDisplacement L (E i)) (Z t) ∂μ) =
      (∏ i, referenceDensityTorusImageSign (γ i)) * ∫ t, tested x y out (Z t) ∂μ := by
  intro A B E owner tested
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  let X (i : Fin q) := x i + Z t (a.blackVertex i)
  let Y (i : Fin q) := y i + Z t (a.whiteVertex i)
  let o (i : Fin n ⊕ Fin q') := out i + Z t (owner i)
  let o' (i : Fin n ⊕ Fin q') := o i + referenceUV_imageDisplacement L (E i)
  let C (X Y : Fin q → ℝ × ℝ) := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ X Y
  let D (X Y : Fin q → ℝ × ℝ) := referenceUV_markedDensity a id id e (C X Y) u S H
  let test (x : (Fin n ⊕ Fin q') → ℝ × ℝ) :=
    referenceUV_liftSign (referenceUV_wrapImages L j x) * F (referenceUV_wrapReanchor L j x)
  have hshift (x y : ℝ × ℝ) (g : ℤ × ℤ) :
      x + referenceUV_imageDisplacement L g + y = x + y + referenceUV_imageDisplacement L g := by
    abel
  have hterm : tested (fun i => x i + referenceUV_imageDisplacement L (A i))
      (fun i => y i + referenceUV_imageDisplacement L (B i))
      (fun i => out i + referenceUV_imageDisplacement L (E i)) (Z t) =
      test o' * D (fun i => X i + referenceUV_imageDisplacement L (A i))
        (fun i => Y i + referenceUV_imageDisplacement L (B i)) := by
    simp only [tested, o', o, X, Y, D, C, test, hshift]
  have hx : D (fun i => X i + referenceUV_imageDisplacement L (A i))
      (fun i => Y i + referenceUV_imageDisplacement L (B i)) =
      ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ i, referenceDensityTorusImageSign (B i)) * D X Y :=
    referenceUV_markedDensity_add_images a e u S H L hL M h N χ ψ X Y A B
  have hw := referenceUV_wrapSign_add_images_of_even L hn j o 0 E
  have hp := referenceUV_wrapReanchor_add_images L j o 0 E
  simp only [add_zero] at hw hp
  change referenceUV_liftSign (referenceUV_wrapImages L j o') =
    referenceUV_liftSign E * referenceUV_liftSign (referenceUV_wrapImages L j o) at hw
  change referenceUV_wrapReanchor L j o' = referenceUV_wrapReanchor L j o at hp
  have htest : test o' = referenceUV_liftSign E * test o := by
    simp only [test, hp, hw, mul_assoc]
  have hprod : (∏ i, referenceDensityTorusImageSign (γ i)) =
      ((∏ i, referenceDensityTorusImageSign (A i)) *
        ∏ i, referenceDensityTorusImageSign (B i)) * referenceUV_liftSign E := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add (a := q) (b := q)]
    rfl
  rw [hterm, hx, htest, hprod]
  change _ = _ * (test o * D X Y)
  ring

end TiltedIsing.Impl.RG
