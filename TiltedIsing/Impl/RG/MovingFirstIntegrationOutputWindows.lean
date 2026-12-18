-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputRestriction
public import TiltedIsing.Impl.RG.FirstTreesOutputWindows
import Mathlib.Tactic

/-! # Global moving coefficients at finite output windows

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Actual source coefficient at a global physical support in a window. -/
noncomputable def firstStepFamilySourceWindowCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) : ℂ :=
  (monomialBasis n).coord (firstTreeWindowLabels sites n S)
    (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)

/-- Compatibility is proved for the actual source coefficients, with no
envelope, nonsingularity or extra source hypothesis. -/
theorem firstStepFamilySourceWindowCoefficient_extend
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ} (h : m ≤ n)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites m) :
    firstStepFamilySourceWindowCoefficient Q L T D y twist c sites m i S =
      firstStepFamilySourceWindowCoefficient Q L T D y twist c sites n i S := by
  have he := firstStepFamilyCanonicalSourceSeriesTerm_coordinate_restrict Q L T D y twist c
    (firstTreeWindowSite sites n) (Fin.castLE h) (fun _ _ hij => hij) i
    (firstTreeWindowLabels sites m S)
  rw [firstTreeWindowLabels_extend sites h S hS] at he
  exact he

/-- A single global source summand. Its coefficient is extracted on the
smallest enumeration prefix containing its support. Nonphysical slots
are absent from the source interaction and consequently have coefficient zero. -/
noncomputable def firstStepFamilySourceGlobalCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    firstStepFamilySourceWindowCoefficient Q L T D y twist c sites
      (firstTreeSupportWindowSize sites S) i S else 0

/-- Extraction in any containing window gives the same global source
coefficient. In particular, its complex value is independent of window size. -/
theorem firstStepFamilySourceGlobalCoefficient_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S =
      firstStepFamilySourceWindowCoefficient Q L T D y twist c sites n i S := by
  have hphysical := firstTreeWindowSupport_physical sites n S hS
  rw [firstStepFamilySourceGlobalCoefficient,if_pos hphysical]
  exact firstStepFamilySourceWindowCoefficient_extend Q L T D y twist c sites
    (firstTreeSupportWindowSize_le sites n S hS) i S
    (firstTreePhysicalSupport_subset_window sites S hphysical)

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilySourceWindowCoefficient_extend`

```lean
theorem firstStepFamilySourceWindowCoefficient_extend
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ} (h : m ≤ n)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites m) :
    firstStepFamilySourceWindowCoefficient Q L T D y twist c sites m i S =
      firstStepFamilySourceWindowCoefficient Q L T D y twist c sites n i S
```

The smaller window is `m` and is included in `n` by `h`. At every support contained in the small window the signed coordinate agrees.

### `firstStepFamilySourceGlobalCoefficient_eq_window`

```lean
theorem firstStepFamilySourceGlobalCoefficient_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S =
      firstStepFamilySourceWindowCoefficient Q L T D y twist c sites n i S
```

The actual source support is `S`, which is contained in the chosen window by `hS`. The global summand equals its coefficient in this window.
-/
