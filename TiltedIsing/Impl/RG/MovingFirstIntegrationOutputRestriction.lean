-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
public import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction
import Mathlib.Tactic

/-! # Exact output restrictions for moving first-step coefficients

Lemma 5.27 [`lem:moving-first-integration`]. Restricting the output window leaves the original
fast covariance and ordered paired-field words intact.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

private theorem firstStepFamilyPatchOriginalExternal_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeOutputRestriction f (firstStepFamilyPatchOriginalExternal S D y c site x) =
      firstStepFamilyPatchOriginalExternal S D y c (site ∘ f) x := by
  unfold firstStepFamilyPatchOriginalExternal
  split_ifs <;> rw [firstTreeOutputRestriction_twoColour] <;> rfl

private theorem firstStepFamilyPatchFullVector_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeExternalGeneratorMap (firstTreeOutputRestriction f)
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site) x) =
      firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c (site ∘ f)) x := by
  apply Prod.ext
  · rfl
  · exact firstStepFamilyPatchOriginalExternal_restrict S D y c site f x

/-- Restriction commutes with each actual paired-source cumulant before
coefficient extraction. The identity preserves the complex coefficient signs. -/
theorem firstStepFamilyCanonicalSourceCumulant_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e r : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site p) =
      firstStepFamilyCanonicalSourceCumulant Q L T D y twist c (site ∘ f) p := by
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
    (firstStepFamilyPatchFullVector_restrict _ D y c site f _)

/-- The exact logarithmic factorial also commutes with restriction. -/
theorem firstStepFamilyCanonicalSourceSeriesTerm_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) =
      firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (site ∘ f) i := by
  simp only [firstStepFamilyCanonicalSourceSeriesTerm,map_smul,
    firstStepFamilyCanonicalSourceCumulant_restrict]

theorem firstStepFamilyCanonicalSourceSeriesTerm_coordinate_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e) (hf : StrictMono f)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (site ∘ f) i) =
    (monomialBasis e).coord (U.image (firstTreeOutputIndex f))
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) := by
  rw [← firstStepFamilyCanonicalSourceSeriesTerm_restrict Q L T D y twist c site f i]
  exact firstTreeOrderedRestriction_coordinate
    (OrderEmbedding.ofStrictMono (firstTreeOutputIndex f)
      (firstTreeOutputIndex_strictMono f hf)) U _

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilyCanonicalSourceCumulant_restrict`

```lean
theorem firstStepFamilyCanonicalSourceCumulant_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e r : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site p) =
      firstStepFamilyCanonicalSourceCumulant Q L T D y twist c (site ∘ f) p
```

The output-site map is `f`. The actual fast covariance is the same on both sides and the external vectors are pulled back.

### `firstStepFamilyCanonicalSourceSeriesTerm_restrict`

```lean
theorem firstStepFamilyCanonicalSourceSeriesTerm_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) =
      firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (site ∘ f) i
```

The same output restriction preserves the logarithmic summand and its factorial.

### `firstStepFamilyCanonicalSourceSeriesTerm_coordinate_restrict`

```lean
theorem firstStepFamilyCanonicalSourceSeriesTerm_coordinate_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e) (hf : StrictMono f)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (site ∘ f) i) =
    (monomialBasis e).coord (U.image (firstTreeOutputIndex f))
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i)
```

The strict order inclusion `hf` preserves the exterior coordinate sign for each monomial `U`.
-/
