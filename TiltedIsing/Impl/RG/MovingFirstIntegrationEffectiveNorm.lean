-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputScaling
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGlobalMarked
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import Mathlib.Tactic

/-! # Uniform anchored norm for the literal moving bulk series

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

theorem firstStepFamilySourceGlobalCoefficient_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) :
    firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S =
      (c : ℂ)^S.card * firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S := by
  by_cases hp : FirstTreePhysicalSupport S
  · simp only [firstStepFamilySourceGlobalCoefficient,hp,ite_true,firstStepFamilySourceWindowCoefficient]
    rw [firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate]
    have hS := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
      (firstTreePhysicalSupport_subset_window sites S hp)
    have hc := congrArg Finset.card hS
    rw [Finset.card_image_of_injective _ (firstTreeWindowOutput_injective _ _)] at hc
    rw [hc]
  · simp [firstStepFamilySourceGlobalCoefficient,hp]

/-- Finite-window marked bounds imply genuine global source convergence
and the full positive spatial and degree weighted anchored norm. -/
theorem firstStepFamilySourceEffectiveKernel_bound_of_marked
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    (∀ x : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
          (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S‖ * c.val^S.card *
            Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) ∧
    anchoredKernelNorm (firstTreeEffectiveKernel (firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites)) a c ≤ δ ∧
    ∀ S : Finset FieldOccurrence, S.Nonempty →
      Summable (fun i => ‖firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S‖) ∧
      Summable (fun i => firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S) := by
  have hweight (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
      ‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c.val sites i S‖ *
          Real.exp (a.val*anchoredTreeLength S) =
      ‖firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S‖ * c.val^S.card *
          Real.exp (a.val*anchoredTreeLength S) := by
    rw [firstStepFamilySourceGlobalCoefficient_scale,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos c.property]
    ring
  have habs (x : FieldOccurrence) := firstStepFamilySourceGlobalCoefficient_absolute_bound
    Q L T D y twist c.val sites a.val δ hbound x
  simp only [hweight] at habs
  exact ⟨habs,firstTreeEffectiveKernel_norm_le_of_absolute_bound _ a c δ habs,
    firstTreeEffectiveKernel_summable_of_absolute_bound _ a c δ hδ habs⟩

/-- The signed kernel uses the same spatial and degree norm as the
unsigned window coordinates, since the output permutation is a sign. -/
theorem movingFirstStepSignedKernel_anchoredNorm_le_of_marked
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (y : ι)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a c ≤ δ := by
  let V := firstTreeEffectiveKernel (firstStepFamilySourceGlobalCoefficient Q L T D y
    (fun _ => 1) 1 sites)
  have hV : anchoredKernelNorm V a c ≤ δ :=
    (firstStepFamilySourceEffectiveKernel_bound_of_marked Q L T D y (fun _ => 1)
      sites a c δ hδ hbound).2.1
  suffices he : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a c =
      anchoredKernelNorm V a c by rwa [he]
  unfold anchoredKernelNorm
  congr 1
  funext x
  apply tsum_congr
  intro S
  by_cases hx : x ∈ S
  · have hne : S.Nonempty := ⟨x, hx⟩
    by_cases hp : FirstTreePhysicalSupport S
    · have hinj : Function.Injective (initialEndpoint_windowTuple sites
          (firstTreeSupportWindowSize sites S)
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
        (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
      obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
      have hn : ‖initialEndpoint_supportSign sites S‖ = 1 := by
        unfold initialEndpoint_supportSign
        rw [hσ]
        rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
      simp only [hx, ite_true, movingFirstStepSignedKernel, hne, hp, and_self,
        norm_mul, hn, one_mul, V, firstTreeEffectiveKernel, firstStepFamilySourceGlobalCoefficient,
        firstStepFamilySourceWindowCoefficient]
    · simp only [hx, ite_true, movingFirstStepSignedKernel, hp, and_false, ite_false,
        norm_zero, zero_mul, V, firstTreeEffectiveKernel, firstStepFamilySourceGlobalCoefficient,
        tsum_zero]
  · simp only [hx, ite_false]

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilySourceGlobalCoefficient_scale`

```lean
theorem firstStepFamilySourceGlobalCoefficient_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) :
    firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S =
      (c : ℂ)^S.card * firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S
```

The factor `c.val^S.card` records the literal field-degree scaling of the support `S`.

### `firstStepFamilySourceEffectiveKernel_bound_of_marked`

```lean
theorem firstStepFamilySourceEffectiveKernel_bound_of_marked
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    (∀ x : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
          (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S‖ * c.val^S.card *
            Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) ∧
    anchoredKernelNorm (firstTreeEffectiveKernel (firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites)) a c ≤ δ ∧
    ∀ S : Finset FieldOccurrence, S.Nonempty →
      Summable (fun i => ‖firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S‖) ∧
      Summable (fun i => firstStepFamilySourceGlobalCoefficient Q L T D y twist 1 sites i S)
```

The common finite-window marked estimate is `hbound`. Its finite budget `δ` bounds the full anchored norm, and the actual nonempty support sums converge absolutely.

### `movingFirstStepSignedKernel_anchoredNorm_le_of_marked`

```lean
theorem movingFirstStepSignedKernel_anchoredNorm_le_of_marked
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (y : ι)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a c ≤ δ
```

The signed original-field coefficient retains the same anchored spatial and degree weights. The support coordinate sign costs one in modulus.
-/
