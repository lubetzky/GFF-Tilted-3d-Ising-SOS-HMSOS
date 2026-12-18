-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalNaturality
import Mathlib.Tactic

/-! # Reindexing original complete vertices under translation

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Canonical selected patches can enumerate their original
black and white vertices differently after translation. Naturality of
the actual Berezin functional removes those enumerations independently
in the two colors. Repeated physical positions across inputs are allowed.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge

/-- Naturality of actual connected Gaussian coefficients under arbitrary
color-preserving occurrence maps, with every external field retained. -/
theorem firstBulkGaussianCumulant_reindex {n m d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin n → Fin m)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun v => ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) (X v)) =
      gaussianCovarianceJointCumulant (C.submatrix b w) X := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map
          (fun v => ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) (X v))).prod =
      externalCovarianceFunctional (C.submatrix b w) ((S.sort (· ≤ ·)).map X).prod := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) ∘ X)).prod = _
    rw [← List.map_map,← map_list_prod]
    exact LinearMap.congr_fun (externalCovarianceFunctional_naturality C b w) _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment,hm]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Transport the finite Gaussian enumeration using a local occurrence
map at every input (the proof of Theorem 5.13 [`thm:bulk-first-step`]). The input label is unchanged. -/
noncomputable def firstBulkPatchIndexMap {n n' : V → ℕ}
    (e : ∀ v, Fin (n v) → Fin (n' v))
    (i : Fin (Fintype.card (Σ v, Fin (n v)))) :
    Fin (Fintype.card (Σ v, Fin (n' v))) :=
  (firstTreePatchEnum n').symm
    ⟨(firstTreePatchEnum n i).1,e _ (firstTreePatchEnum n i).2⟩

theorem firstBulkPatchEnum_index {n n' : V → ℕ}
    (e : ∀ v, Fin (n v) → Fin (n' v))
    (i : Fin (Fintype.card (Σ v, Fin (n v)))) :
    firstTreePatchEnum n' (firstBulkPatchIndexMap e i) =
      ⟨(firstTreePatchEnum n i).1,e _ (firstTreePatchEnum n i).2⟩ :=
  (firstTreePatchEnum n').apply_symm_apply _

theorem firstBulkPatchIndex_slot {n n' : V → ℕ}
    (e : ∀ v, Fin (n v) → Fin (n' v)) (v : V) (i : Fin (n v)) :
    firstBulkPatchIndexMap e ((firstTreePatchEnum n).symm ⟨v,i⟩) =
      (firstTreePatchEnum n').symm ⟨v,e v i⟩ := by
  unfold firstBulkPatchIndexMap
  rw [Equiv.apply_symm_apply]

/-- Transport original paired-word slots, independently in each color. -/
def firstBulkPatchWordMap {n n' : V → ℕ}
    (ew eb : ∀ v, Fin (n v) → Fin (n' v)) (v : V)
    (x : Fin (n v) × Bool) : Fin (n' v) × Bool :=
  (if x.2 then ew v x.1 else eb v x.1,x.2)

/-- The original fast covariance pulls back to exactly the old one
when the local endpoint maps implement a common physical translation. -/
theorem firstBulkOriginalCovariance_reindex_translate
    {n n' t t' : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstIntegrationCutoff) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z) :
    (firstTreePatchOriginalCovariance S' D).submatrix
      (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb) =
      firstTreePatchOriginalCovariance S D := by
  ext i j
  change firstIntegrationFastKernel D
    (selectedPatchFourierCoord
      (-(S' (firstTreePatchEnum n' (firstBulkPatchIndexMap eb j)).1).black
        (firstTreePatchEnum n' (firstBulkPatchIndexMap eb j)).2) -
      selectedPatchFourierCoord
      (-(S' (firstTreePatchEnum n' (firstBulkPatchIndexMap ew i)).1).white
        (firstTreePatchEnum n' (firstBulkPatchIndexMap ew i)).2)) =
    firstIntegrationFastKernel D
      (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
        (firstTreePatchEnum n j).2) -
       selectedPatchFourierCoord (-(S (firstTreePatchEnum n i).1).white
        (firstTreePatchEnum n i).2))
  rw [firstBulkPatchEnum_index,firstBulkPatchEnum_index]
  simp only [hb,hw,add_sub_add_right_eq_sub]

/-- The same occurrence maps carry the actual fast-plus-slow field
vectors to their translated versions. No bound or selected-matrix
identity is substituted for this equality of complex vectors. -/
theorem firstBulkOriginalFullVector_reindex_translate
    {n n' t t' : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (site : Fin d → ℤ × ℤ) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z)
    (v : V) (x : Fin (n v) × Bool) :
    gaussianExternalGeneratorMap (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb)
      (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site)
        (⟨v,x.1⟩,x.2)) =
      firstTreePatchFullVector
        (firstTreePatchOriginalExternal S' D ζ radius c (fun j => site j + z))
        (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2) := by
  rcases x with ⟨i,b⟩
  cases b <;>
    simp [firstTreePatchFullVector,gaussianExternalGeneratorMap,
      firstBulkPatchIndex_slot,firstBulkPatchWordMap,firstTreePatchOriginalExternal,hb,hw]

/-- Translation and independent local reindexings preserve the actual
original-word cumulant. This includes every complex sign and every
remaining-field coefficient; no norm comparison is used. -/
theorem firstBulkOriginalWordCumulant_reindex_translate
    {n n' t t' : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (site : Fin d → ℤ × ℤ) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z)
    (word : ∀ v, List (Fin (n v) × Bool)) (coefficient : V → ℂ) :
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S' D)
      (fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector
          (firstTreePatchOriginalExternal S' D ζ radius c (fun j => site j + z))
          (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2)))).prod) =
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
      (fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site)
          (⟨v,x.1⟩,x.2)))).prod) := by
  let X := fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
    (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site)
      (⟨v,x.1⟩,x.2)))).prod
  have he (v : V) :
      coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector
          (firstTreePatchOriginalExternal S' D ζ radius c (fun j => site j + z))
          (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2)))).prod =
      ExteriorAlgebra.map (gaussianExternalGeneratorMap
        (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb)) (X v) := by
    simp only [X,map_smul,map_list_prod, List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι,
      firstBulkOriginalFullVector_reindex_translate S S' ew eb D ζ radius c site z hb hw]
  simp_rw [he]
  rw [firstBulkGaussianCumulant_reindex,
    firstBulkOriginalCovariance_reindex_translate S S' ew eb D z hb hw]

end TiltedIsing.Impl.RG
