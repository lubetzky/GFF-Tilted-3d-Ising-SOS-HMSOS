-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceScaling
public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import Mathlib.Tactic

/-! # Exact degree scaling of moving first-step coefficients

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

private theorem firstStepFamilyPatchOriginalExternal_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) :
    firstStepFamilyPatchOriginalExternal S D y c site x =
      (c : ℂ) • firstStepFamilyPatchOriginalExternal S D y 1 site x := by
  unfold firstStepFamilyPatchOriginalExternal
  split_ifs <;> rw [firstTreeTwoColourVector_smul]
  all_goals congr 1 <;> funext j <;> simp only [one_mul,mul_zero,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_one] <;> ring

private theorem firstStepFamilyPatchFullVector_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) :
    firstTreeExternalGeneratorMap ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y 1 site) x) =
      firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site) x := by
  apply Prod.ext
  · rfl
  · exact (firstStepFamilyPatchOriginalExternal_scale S D y c site x).symm

theorem firstStepFamilyCanonicalSourceCumulant_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstStepFamilyCanonicalSourceCumulant Q L T D y twist 1 site p) =
      firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site p := by
  unfold firstStepFamilyCanonicalSourceCumulant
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
    (firstStepFamilyPatchFullVector_scale _ D y c site _)

/-- The field-degree weight is a theorem about the actual source
summands, including their logarithmic factorial and ordering signs. -/
theorem firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) =
    (c : ℂ)^U.card * (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist 1 site i) := by
  have he := congrArg ((monomialBasis d).coord U)
    (firstStepFamilyCanonicalSourceCumulant_scale Q L T D y twist c site i.2)
  simp only [Module.Basis.coord_apply] at he
  rw [diracScalarMap_coordinate] at he
  simp only [firstStepFamilyCanonicalSourceSeriesTerm,map_smul,smul_eq_mul]
  simp only [Module.Basis.coord_apply]
  rw [← he]
  ring

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilyCanonicalSourceCumulant_scale`

```lean
theorem firstStepFamilyCanonicalSourceCumulant_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstStepFamilyCanonicalSourceCumulant Q L T D y twist 1 site p) =
      firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site p
```

Scaling the external field multiplies each external generator by `c` and leaves the original fast cumulant intact.

### `firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate`

```lean
theorem firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) =
    (c : ℂ)^U.card * (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist 1 site i)
```

The external monomial is `U`. The weight factor is precisely its field degree power of `c`, with the original logarithmic factor retained.
-/
