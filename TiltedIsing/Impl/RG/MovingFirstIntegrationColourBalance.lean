-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Colour balance of the moving signed coefficient series

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The moving fast and slow multipliers
preserve the charge of each paired field. The output-coordinate
selection therefore retains equal numbers of black and white fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

private theorem movingFullVector_scale
    {ι V : Type*} [Fintype V] [LinearOrder V]
    {C : FirstStepFamilyConstants} {n q : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (q v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin d → ℤ × ℤ) (t : ℂ) (x : FirstTreePatchLabel n) :
    initialEndpoint_totalColourMap (Fintype.card (Σ v, Fin (n v))) d t
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site) x) =
      (if x.2 then t else t⁻¹) •
        firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site) x := by
  rcases x with ⟨⟨v,i⟩,b⟩
  cases b <;>
    simp only [initialEndpoint_totalColourMap, firstTreePatchFullVector,
      firstStepFamilyPatchOriginalExternal, Bool.false_eq_true, ite_false, ite_true,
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

/-- The paired-field summand at each moving chart member vanishes at
every output monomial with unequal black and white counts. -/
theorem firstStepFamilyCanonicalSourceSeriesTerm_unbalanced
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) = 0 := by
  unfold firstStepFamilyCanonicalSourceSeriesTerm
  rw [map_smul]
  suffices h : (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site i.2) = 0 by rw [h, smul_zero]
  apply initialEndpoint_coordinate_eq_zero_of_unbalanced _ _ U hU
  unfold firstStepFamilyCanonicalSourceCumulant
  rw [← initialEndpoint_cumulant_colourMap _ 2 (by norm_num)]
  congr 1
  funext v
  rw [map_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι, movingFullVector_scale, map_smul]
  rw [list_prod_scalars]
  have hp := ((firstTreeCanonicalSourceWord_perm L T (i.2 v)).map
    (fun x => if x.2 then (2 : ℂ) else (2 : ℂ)⁻¹)).prod_eq
  simp only [List.map_append, List.map_ofFn, List.prod_append, List.prod_ofFn, Function.comp_def,
    ite_true, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow] at hp
  rw [hp, one_smul]

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilyCanonicalSourceSeriesTerm_unbalanced`

```lean
theorem firstStepFamilyCanonicalSourceSeriesTerm_unbalanced
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) = 0
```

The unequal output charge is `hU`. Each actual labelled input tuple contributes zero in this coordinate.
-/
