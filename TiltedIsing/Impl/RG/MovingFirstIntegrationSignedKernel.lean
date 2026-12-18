-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationColourBalance
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesBalance
public import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import Mathlib.Tactic

/-! # The signed bulk coefficients of the moving first integration

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The finite output coordinates are
transported to the physical exterior order with their exact sign.
Nonempty physical supports represent the interaction coefficients.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- The actual zero-source coefficients before Fermi splitting. The
vacuum coefficient is suppressed in the connected interaction. -/
@[expose] noncomputable def movingFirstStepSignedKernel
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence) : ℂ :=
  if S.Nonempty ∧ FirstTreePhysicalSupport S then
    let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    initialEndpoint_supportSign sites S *
      ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, (monomialBasis d).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T K y (fun _ => 1) c
          (firstTreeWindowSite sites d) i)
  else 0

/-- The signed coefficients preserve continuity at each fixed support
under the fixed-output continuity of the same series. -/
theorem movingFirstStepSignedKernel_continuous_of_coefficient_continuity
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (hc : ∀ (d : ℕ) (site : Fin d → ℤ × ℤ), Function.Injective site →
      ∀ U : Finset (Fin (2*d)), U.Nonempty →
        Continuous fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          (monomialBasis d).coord U
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T K y (fun _ => 1) c site i))
    (S : Finset FieldOccurrence) :
    Continuous fun y => movingFirstStepSignedKernel Q K L T c sites y S := by
  unfold movingFirstStepSignedKernel
  by_cases hS : S.Nonempty ∧ FirstTreePhysicalSupport S
  · simp only [hS]
    apply continuous_const.mul
    let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    apply hc d (firstTreeWindowSite sites d) (sites.injective.comp Fin.val_injective) U
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hS.2)
    exact Finset.image_nonempty.mp (him.symm ▸ hS.1)
  · simp only [hS, ite_false]
    exact continuous_const

/-- An unbalanced physical support has zero signed coefficient at
every moving parameter. The result applies to the whole cumulant sum. -/
theorem movingFirstStepSignedKernel_unbalanced
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (y : ι) (S : Finset FieldOccurrence) (hS : ¬ InitialEndpointBalancedSupport S) :
    movingFirstStepSignedKernel Q K L T c sites y S = 0 := by
  unfold movingFirstStepSignedKernel
  split_ifs with h
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S h.2)
    have hc₀ := initialEndpoint_window_colourCount sites d U 0
    have hc₁ := initialEndpoint_window_colourCount sites d U 1
    rw [him] at hc₀ hc₁
    have hfilter (b : Fin 4) (v : FieldOccurrence) : v.1 = b ↔ v.1.val = b.val := Fin.ext_iff
    have hu : (U.filter (fun j => j.val < d)).card ≠
        (U.filter (fun j => ¬ j.val < d)).card := by
      intro he
      apply hS
      unfold InitialEndpointBalancedSupport
      simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, ite_false,
        Nat.one_ne_zero, hfilter] using hc₀.trans (he.trans hc₁.symm)
    have hzero (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      firstStepFamilyCanonicalSourceSeriesTerm_unbalanced Q K y L T (fun _ => 1) c
        (firstTreeWindowSite sites d) i U hu
    change initialEndpoint_supportSign sites S *
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, (monomialBasis d).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T K y (fun _ => 1) c
          (firstTreeWindowSite sites d) i)) = 0
    simp only [hzero, tsum_zero, mul_zero]
  · rfl

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `movingFirstStepSignedKernel_continuous_of_coefficient_continuity`

```lean
theorem movingFirstStepSignedKernel_continuous_of_coefficient_continuity
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (hc : ∀ (d : ℕ) (site : Fin d → ℤ × ℤ), Function.Injective site →
      ∀ U : Finset (Fin (2*d)), U.Nonempty →
        Continuous fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          (monomialBasis d).coord U
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T K y (fun _ => 1) c site i))
    (S : Finset FieldOccurrence) :
    Continuous fun y => movingFirstStepSignedKernel Q K L T c sites y S
```

The common coefficient continuity is `hc`. The conclusion concerns the coefficient on a fixed physical support `S` after transport of its exterior sign.

### `movingFirstStepSignedKernel_unbalanced`

```lean
theorem movingFirstStepSignedKernel_unbalanced
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (y : ι) (S : Finset FieldOccurrence) (hS : ¬ InitialEndpointBalancedSupport S) :
    movingFirstStepSignedKernel Q K L T c sites y S = 0
```

The signed support fails the black-white balance condition by `hS`. The full coefficient vanishes for each moving parameter.
-/
