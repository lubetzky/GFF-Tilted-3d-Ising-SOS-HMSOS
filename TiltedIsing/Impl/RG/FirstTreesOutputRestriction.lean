-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceConvergence
public import TiltedIsing.Impl.RG.FirstTreesExternalNaturality
import Mathlib.Tactic

/-! # Compatibility of actual source cumulants under output restriction

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Restriction acts on external generators, leaving the
fast covariance and the ordered paired-edge words unchanged. Thus it
retains all exterior signs, including for relabelings of output windows.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The colour-preserving index map induced by an output-site map. -/
def firstTreeOutputIndex {d e : ℕ} (f : Fin d → Fin e)
    (j : Fin (2*d)) : Fin (2*e) :=
  if h : j.val < d then ⟨(f ⟨j.val,h⟩).val,by omega⟩
  else ⟨e+(f ⟨j.val-d,by omega⟩).val,by omega⟩

/-- Pull back the coordinates of the remaining fields to an output
window. No injectivity or ordering assumption is needed for naturality. -/
def firstTreeOutputRestriction {d e : ℕ} (f : Fin d → Fin e) :
    GeneratorSpace e →ₗ[ℂ] GeneratorSpace d where
  toFun v := fun j => v (firstTreeOutputIndex f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An increasing site inclusion preserves the order of both colour blocks. -/
theorem firstTreeOutputIndex_strictMono {d e : ℕ} (f : Fin d → Fin e)
    (hf : StrictMono f) : StrictMono (firstTreeOutputIndex f) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < d
  · by_cases hj : j.val < d
    · simp only [firstTreeOutputIndex,dif_pos hi,dif_pos hj,Fin.mk_lt_mk]
      exact (Fin.lt_def).mp (hf (show (⟨i.val,hi⟩ : Fin d) < ⟨j.val,hj⟩ from hij'))
    · simp only [firstTreeOutputIndex,dif_pos hi,dif_neg hj,Fin.mk_lt_mk]
      have h := (f ⟨i.val,hi⟩).isLt
      omega
  · have hj : ¬ j.val < d := by omega
    simp only [firstTreeOutputIndex,dif_neg hi,dif_neg hj,Fin.mk_lt_mk]
    have h := hf (show (⟨i.val-d,by omega⟩ : Fin d) < ⟨j.val-d,by omega⟩ by
      change i.val-d < j.val-d; omega)
    exact Nat.add_lt_add_left h e

theorem firstTreeOutputRestriction_twoColour {d e : ℕ}
    (f : Fin d → Fin e) (v w : Fin e → ℂ) :
    firstTreeOutputRestriction f (firstTreeTwoColourVector v w) =
      firstTreeTwoColourVector (v ∘ f) (w ∘ f) := by
  funext j
  simp only [firstTreeOutputRestriction,LinearMap.coe_mk,AddHom.coe_mk,
    firstTreeTwoColourVector]
  by_cases h : j.val < d
  · have hj : Fin.cast (two_mul d) j = (⟨j.val,h⟩ : Fin d).castAdd d := Fin.ext rfl
    have hf : Fin.cast (two_mul e) (firstTreeOutputIndex f j) =
        (f ⟨j.val,h⟩).castAdd e := by simp [firstTreeOutputIndex,h]; rfl
    rw [hj,hf,Fin.append_left,Fin.append_left]
    rfl
  · have hj : Fin.cast (two_mul d) j =
        Fin.natAdd d (⟨j.val-d,by omega⟩ : Fin d) := Fin.ext (by simp; omega)
    have hf : Fin.cast (two_mul e) (firstTreeOutputIndex f j) =
        Fin.natAdd e (f ⟨j.val-d,by omega⟩) := by
      rw [firstTreeOutputIndex,dif_neg h]
      apply Fin.ext
      rfl
    rw [hj,hf,Fin.append_right,Fin.append_right]
    rfl

theorem firstTreePatchOriginalExternal_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeOutputRestriction f (firstTreePatchOriginalExternal S D ζ radius c site x) =
      firstTreePatchOriginalExternal S D ζ radius c (site ∘ f) x := by
  unfold firstTreePatchOriginalExternal
  split_ifs <;> rw [firstTreeOutputRestriction_twoColour] <;> rfl

theorem firstTreePatchFullVector_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeExternalGeneratorMap (firstTreeOutputRestriction f)
      (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site) x) =
      firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c (site ∘ f)) x := by
  apply Prod.ext
  · rfl
  · exact firstTreePatchOriginalExternal_restrict S D ζ radius c site f x

/-- Restriction commutes with each actual paired-source cumulant before
coefficient extraction. This is a complex equality, not only a norm bound. -/
theorem firstTreeCanonicalSourceCumulant_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d e r : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c site p) =
      firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c (site ∘ f) p := by
  unfold firstTreeCanonicalSourceCumulant
  rw [← firstTreeExternalCumulant_naturality]
  congr 1
  funext v
  rw [map_smul,map_list_prod,List.map_map]
  congr 1
  apply congrArg List.prod
  apply congrArg (fun g => List.map g (firstTreeCanonicalSourceWord L T (p v)))
  funext x
  simp only [Function.comp_apply]
  rw [ExteriorAlgebra.map_apply_ι]
  exact congrArg (ExteriorAlgebra.ι ℂ)
    (firstTreePatchFullVector_restrict _ D ζ radius c site f _)

/-- The exact logarithmic factorial also commutes with restriction. -/
theorem firstTreeCanonicalSourceSeriesTerm_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i) =
      firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c (site ∘ f) i := by
  simp only [firstTreeCanonicalSourceSeriesTerm,map_smul,
    firstTreeCanonicalSourceCumulant_restrict]

end TiltedIsing.Impl.RG
