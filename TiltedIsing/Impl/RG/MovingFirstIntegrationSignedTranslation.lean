-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
public import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesWindowReindex
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedTranslation
import Mathlib.Tactic

/-! # Translation in the physical exterior order

Lemma 5.27 [`lem:moving-first-integration`]. Transport through any common finite output window
before summing, then translate the fixed-order coefficients.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable [LinearOrder FieldOccurrence]

/-- Actual finite first-step coefficient in the physical occurrence basis. -/
@[expose] noncomputable def movingFirstStepSignedWindowCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_exteriorBasis.repr
    (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c
        (firstTreeWindowSite sites n) i)) S

/-- Arbitrary inclusions preserve signed coefficients of all retained supports. -/
theorem movingFirstStepSignedWindowCoefficient_include
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hf : Function.Injective f) (hsite : ∀ i, sites' (f i).val = sites i.val)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d) :
    movingFirstStepSignedWindowCoefficient Q L T D y c sites d i S =
      movingFirstStepSignedWindowCoefficient Q L T D y c sites' e i S := by
  have he : firstTreeWindowSite sites' e ∘ f = firstTreeWindowSite sites d := by
    funext j
    exact hsite j
  unfold movingFirstStepSignedWindowCoefficient
  rw [← he, ← firstStepFamilyCanonicalSourceSeriesTerm_restrict,
    initialEndpoint_windowInteraction_restrict sites sites' f hf hsite,
    initialEndpoint_supportProjection_coordinate _ S hS]

/-- Any two finite windows containing a given support have the same
actual complex coefficient after transport to the physical basis. -/
theorem movingFirstStepSignedWindowCoefficient_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) (d d' : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d)
    (hS' : S ⊆ firstTreeWindowSupport sites' d') :
    movingFirstStepSignedWindowCoefficient Q L T D y c sites d i S =
      movingFirstStepSignedWindowCoefficient Q L T D y c sites' d' i S := by
  let e := max (Finset.univ.sup (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
  let f : Fin d → Fin e := fun j => ⟨sites'.symm (sites j.val), by
    have h := Finset.le_sup (f := fun j : Fin d => sites'.symm (sites j.val) + 1)
      (Finset.mem_univ j)
    have he := le_max_left (Finset.univ.sup
      (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
    dsimp only [e]
    omega⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Fin.ext
    exact sites.injective (sites'.symm.injective (congrArg Fin.val hjk))
  have he' : d' ≤ e := le_max_right _ _
  exact (movingFirstStepSignedWindowCoefficient_include Q L T D y c
    sites sites' f hf (fun j => sites'.apply_symm_apply _) i S hS).trans
    (movingFirstStepSignedWindowCoefficient_include Q L T D y c
      sites' sites' (Fin.castLE he') (Fin.castLE_injective he') (fun _ => rfl) i S hS').symm

/-- Signed infinite-support summand, extracted on the exhaustive window
containing its support. Nonphysical labels remain absent. -/
@[expose] noncomputable def movingFirstStepSignedGlobalCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    movingFirstStepSignedWindowCoefficient Q L T D y c sites
      (firstTreeSupportWindowSize sites S) i S else 0

theorem movingFirstStepSignedGlobalCoefficient_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (sites sites' : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    movingFirstStepSignedGlobalCoefficient Q L T D y c sites i S =
      movingFirstStepSignedGlobalCoefficient Q L T D y c sites' i S := by
  unfold movingFirstStepSignedGlobalCoefficient
  split_ifs with h
  · exact movingFirstStepSignedWindowCoefficient_independent Q L T D y c
      sites sites' _ _ i S (firstTreePhysicalSupport_subset_window sites S h)
      (firstTreePhysicalSupport_subset_window sites' S h)
  · rfl

/-- The full moving signed coefficient is independent of the enumeration
used to form the finite output windows. -/
theorem movingFirstStepSignedKernel_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) :
    movingFirstStepSignedKernel Q D L T c sites y =
      movingFirstStepSignedKernel Q D L T c sites' y := by
  funext S
  by_cases hS : S.Nonempty ∧ FirstTreePhysicalSupport S
  · have he (σ : ℕ ≃ (ℤ × ℤ)) :
        movingFirstStepSignedKernel Q D L T c σ y S =
          ∑' i, movingFirstStepSignedGlobalCoefficient Q L T D y c σ i S := by
      rw [movingFirstStepSignedKernel, if_pos hS, ← tsum_mul_left]
      simp only [movingFirstStepSignedGlobalCoefficient, if_pos hS.2]
      apply tsum_congr
      intro i
      unfold movingFirstStepSignedWindowCoefficient
      have him := firstTreeWindowLabels_image σ (firstTreeSupportWindowSize σ S) S
        (firstTreePhysicalSupport_subset_window σ S hS.2)
      have he := initialEndpoint_windowInteraction_coordinate σ
        (firstTreeSupportWindowSize σ S)
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c
          (firstTreeWindowSite σ (firstTreeSupportWindowSize σ S)) i)
        (firstTreeWindowLabels σ (firstTreeSupportWindowSize σ S) S)
      rw [him] at he
      exact (mul_comm _ _).trans he.symm
    rw [he sites, he sites']
    exact tsum_congr fun i => movingFirstStepSignedGlobalCoefficient_independent
      Q L T D y c sites sites' i S
  · simp [movingFirstStepSignedKernel, hS]

/-- Translation of the actual bulk series includes the sign of the
permutation of the physical exterior generators. -/
theorem movingFirstStepSignedKernel_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (z : HexCoord) (S : Finset FieldOccurrence)
    (hS : FirstTreePhysicalSupport S) :
    movingFirstStepSignedKernel Q D L T c sites y (S.image (firstBulkFieldTranslation z)) =
      movingFirstStepSignedKernel Q D L T c sites y S *
        initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  by_cases hn : S.Nonempty
  · conv_lhs => rw [movingFirstStepSignedKernel_independent Q L T D y c sites
      (firstBulkSitesTranslation z sites)]
    have hp := (firstBulkPhysicalSupport_translate z S).2 hS
    simp only [movingFirstStepSignedKernel, hn, Finset.image_nonempty.mpr hn, hS, hp, and_self,
      ite_true, firstBulkWindowLabels_translate,
      initialEndpoint_supportSign_translate sites z S hS]
    rw [← (firstBulkTupleTranslation z).tsum_eq]
    have he : (∑' i, (monomialBasis (firstTreeSupportWindowSize sites S)).coord
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c
          (firstTreeWindowSite (firstBulkSitesTranslation z sites) (firstTreeSupportWindowSize sites S))
          (firstBulkTupleTranslation z i))) =
      ∑' i, (monomialBasis (firstTreeSupportWindowSize sites S)).coord
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c
          (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i) := by
      apply tsum_congr
      intro i
      exact congrArg _ (firstStepFamilyCanonicalSeriesTerm_translate Q L L T T D y (fun _ => 1) c
        (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) z i)
    rw [firstBulkSupportWindowSize_translate, he]
    ring
  · simp [movingFirstStepSignedKernel, hn]

end TiltedIsing.Impl.RG
