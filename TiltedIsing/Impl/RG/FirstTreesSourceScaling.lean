-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOutputRestriction
import Mathlib.Tactic

/-! # Exact field-degree weights of the actual source series

Proposition 5.12 [`prop:conditional-first-step`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The parameter `c` in the external
convolution vectors scales each remaining field. Extraction therefore
produces exactly `c^|S|`; the underlying unweighted kernel is independent
of the prescribed norm weight.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

theorem firstTreeTwoColourVector_smul {d : ℕ} (z : ℂ) (v w : Fin d → ℂ) :
    z • firstTreeTwoColourVector v w =
      firstTreeTwoColourVector (fun j => z*v j) (fun j => z*w j) := by
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,firstTreeTwoColourVector]
  generalize Fin.cast (two_mul d) j = k
  have hr (i : Fin d) : i.addNat d = Fin.natAdd d i := Fin.ext (Nat.add_comm _ _)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    simp only [hr,Fin.append_left,Fin.append_right]

theorem firstTreePatchOriginalExternal_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) :
    firstTreePatchOriginalExternal S D ζ radius c site x =
      (c : ℂ) • firstTreePatchOriginalExternal S D ζ radius 1 site x := by
  unfold firstTreePatchOriginalExternal
  split_ifs <;> rw [firstTreeTwoColourVector_smul]
  all_goals congr 1 <;> funext j <;> simp only [one_mul,mul_zero,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_one] <;> ring

theorem firstTreePatchFullVector_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) :
    firstTreeExternalGeneratorMap ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius 1 site) x) =
      firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site) x := by
  apply Prod.ext
  · rfl
  · exact (firstTreePatchOriginalExternal_scale S D ζ radius c site x).symm

theorem firstTreeCanonicalSourceCumulant_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstTreeCanonicalSourceCumulant Q L T D twist ζ radius 1 site p) =
      firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c site p := by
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
    (firstTreePatchFullVector_scale _ D ζ radius c site _)

/-- The field-degree weight is a theorem about the actual source
summands, including their logarithmic factorial and ordering signs. -/
theorem firstTreeCanonicalSourceSeriesTerm_scale_coordinate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i) =
    (c : ℂ)^U.card * (monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius 1 site i) := by
  have he := congrArg ((monomialBasis d).coord U)
    (firstTreeCanonicalSourceCumulant_scale Q L T D twist ζ radius c site i.2)
  simp only [Module.Basis.coord_apply] at he
  rw [diracScalarMap_coordinate] at he
  simp only [firstTreeCanonicalSourceSeriesTerm,map_smul,smul_eq_mul]
  simp only [Module.Basis.coord_apply]
  rw [← he]
  ring

end TiltedIsing.Impl.RG
