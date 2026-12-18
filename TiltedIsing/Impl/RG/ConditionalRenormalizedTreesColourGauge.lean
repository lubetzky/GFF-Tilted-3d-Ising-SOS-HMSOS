-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesColourGauge
public import TiltedIsing.Impl.RG.FirstSourcesOutputRestriction
import Mathlib.Tactic

/-! # Colour gauge invariance of the actual first-step output

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every complete input has equally many
black and white slots. Fast integration preserves the opposite colour
rescaling, so the remaining external polynomial is colour invariant.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Opposite colour scaling on both fast and remaining fields. -/
@[expose] noncomputable def initialEndpoint_totalColourMap (n d : ℕ) (t : ℂ) :=
  (gaussianDiagonalScale (gaussianColourWeights n t)).prodMap
    (gaussianDiagonalScale (gaussianColourWeights d t))

/-- A pure colour convolution has exactly its original field charge. -/
theorem initialEndpoint_twoColour_scale {d : ℕ} (t : ℂ) (f g : Fin d → ℂ) :
    gaussianDiagonalScale (gaussianColourWeights d t) (firstTreeTwoColourVector f g) =
      firstTreeTwoColourVector (fun i => t * f i) (fun i => t⁻¹ * g i) := by
  funext j
  change (if j.val < d then t else t⁻¹) * Fin.append f g (Fin.cast (two_mul d) j) =
    Fin.append (fun i => t * f i) (fun i => t⁻¹ * g i) (Fin.cast (two_mul d) j)
  by_cases h : j.val < d
  · have hj : Fin.cast (two_mul d) j = (⟨j.val,h⟩ : Fin d).castAdd d := Fin.ext rfl
    rw [if_pos h, hj, Fin.append_left, Fin.append_left]
  · have hj : Fin.cast (two_mul d) j = Fin.natAdd d (⟨j.val-d,by omega⟩ : Fin d) :=
      Fin.ext (by simp; omega)
    rw [if_neg h, hj, Fin.append_right, Fin.append_right]

/-- Each actual fast-plus-slow vector has its prescribed colour charge. -/
theorem initialEndpoint_fullVector_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n q : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (q v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (t : ℂ) (x : FirstTreePatchLabel n) :
    initialEndpoint_totalColourMap (Fintype.card (Σ v, Fin (n v))) d t
      (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site) x) =
      (if x.2 then t else t⁻¹) •
        firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site) x := by
  rcases x with ⟨⟨v,i⟩,b⟩
  cases b <;>
    simp only [initialEndpoint_totalColourMap, firstTreePatchFullVector,
      firstTreePatchOriginalExternal, Bool.false_eq_true, if_false, if_true,
      LinearMap.prodMap_apply, gaussianDiagonalScale_black, gaussianDiagonalScale_white,
      initialEndpoint_twoColour_scale, Prod.smul_mk]
  all_goals
    congr 1
    funext j
    simp only [firstTreeTwoColourVector, Pi.smul_apply, smul_eq_mul]
    generalize Fin.cast (two_mul d) j = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simp only [Fin.append_left, mul_zero]
    · simp only [Fin.append_right, mul_zero]

private theorem list_prod_scalars {A : Type*} {Y : Type*} [Ring Y] [Algebra ℂ Y]
    (l : List A) (s : A → ℂ) (v : A → Y) :
    (l.map (fun x => s x • v x)).prod = (l.map s).prod • (l.map v).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Fast integration intertwines simultaneous colour scaling with the
external scaling, for every actual connected Gaussian coefficient. -/
theorem initialEndpoint_cumulant_colourMap
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (ht : t ≠ 0)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (initialEndpoint_totalColourMap n d t) (X i)) =
      ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights d t))
        (gaussianCovarianceJointCumulant C X) := by
  have he : initialEndpoint_totalColourMap n d t =
      (firstTreeExternalGeneratorMap (n := n) (gaussianDiagonalScale (gaussianColourWeights d t))).comp
        (firstTreeExternalColourMap n d t) := by
    ext x <;> rfl
  simp only [he, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [firstTreeExternalCumulant_naturality,
    firstTreeCumulant_map_of_functional_invariant C _
      (firstTreeExternalCovarianceFunctional_colourScale C t ht)]

/-- The actual mixed-source cumulant is invariant under external colour
rescaling, with arbitrary repeated inputs and arbitrary coefficients. -/
theorem initialEndpoint_combinedCumulant_colourInvariant
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (t : ℂ) (ht : t ≠ 0) :
    ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights d t))
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient) =
      firstSourceCombinedCumulant L T D ζ radius c site p coefficient := by
  unfold firstSourceCombinedCumulant
  rw [← initialEndpoint_cumulant_colourMap _ t ht]
  congr 1
  funext v
  rw [map_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι, initialEndpoint_fullVector_scale,
    map_smul]
  rw [list_prod_scalars]
  have hp := ((firstSourceCombinedWord_perm L T (p v)).map
    (fun x => if x.2 then t else t⁻¹)).prod_eq
  simp only [List.map_append, List.map_ofFn, List.prod_append, List.prod_ofFn, Function.comp_def,
    if_true, Bool.false_eq_true, if_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, mul_inv_cancel₀ ht, one_pow] at hp
  rw [hp, one_smul]

end TiltedIsing.Impl.RG
