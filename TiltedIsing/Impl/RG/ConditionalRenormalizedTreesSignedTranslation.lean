-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
public import TiltedIsing.Impl.RG.BulkFirstStepWindowLimitNode
import Mathlib.Tactic

/-! # Translation invariance of the actual ordered initial interaction

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The two exterior signs cancel after
transporting the actual infinite coefficients to a fixed enumeration.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge
variable [LinearOrder FieldOccurrence]

/-- Support-coordinate sign under translation of the actual output window. -/
theorem initialEndpoint_supportSign_translate
    (sites : ℕ ≃ (ℤ × ℤ)) (z : HexCoord) (S : Finset FieldOccurrence)
    (hS : FirstTreePhysicalSupport S) :
    initialEndpoint_supportSign (firstBulkSitesTranslation z sites)
      (S.image (firstBulkFieldTranslation z)) =
      initialEndpoint_supportSign sites S *
        initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  unfold initialEndpoint_supportSign
  rw [firstBulkSupportWindowSize_translate, firstBulkWindowLabels_translate]
  have he : initialEndpoint_windowTuple (firstBulkSitesTranslation z sites)
      (firstTreeSupportWindowSize sites S)
      (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S) =
      firstBulkFieldTranslation z ∘ initialEndpoint_windowTuple sites
        (firstTreeSupportWindowSize sites S)
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S) := by
    funext i
    exact firstBulkWindowOutput_translate z sites _ _
  rw [he, initialEndpoint_orderingSign_transport]
  · rw [initialEndpoint_windowTuple_support, firstTreeWindowLabels_image sites _ S
      (firstTreePhysicalSupport_subset_window sites S hS)]
  · exact (firstTreeWindowOutput_injective sites _).comp
      (Finset.orderEmbOfFin _ rfl).injective

/-- The actual zero-source infinite kernel, with physical coordinate signs. -/
@[expose] noncomputable def initialEndpoint_bulkSignedKernel
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) : Finset FieldOccurrence → ℂ :=
  initialEndpoint_signedEffectiveKernel (firstSourceFiniteInputMap ∅)
    (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
    L T D ζ radius sites

/-- On one fixed enumeration, the signed support coefficient has exactly
the exterior transport sign. This is an equality of infinite kernels. -/
theorem initialEndpoint_bulkSignedKernel_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (z : HexCoord) (S : Finset FieldOccurrence)
    (hS : FirstTreePhysicalSupport S) :
    initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites
      (S.image (firstBulkFieldTranslation z)) =
      initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites S *
        initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  unfold initialEndpoint_bulkSignedKernel
  conv_lhs => rw [initialEndpoint_signedEffectiveKernel_independent _ _ L T D ζ radius sites
    (firstBulkSitesTranslation z sites)]
  rw [initialEndpoint_signedEffectiveKernel_eq,
    firstBulkZeroSourceTranslationAt Q L T D twist ζ radius sites z S,
    initialEndpoint_supportSign_translate sites z S hS]
  rw [← mul_assoc, ← initialEndpoint_signedEffectiveKernel_eq]

/-- Translation invariance of the alternating ordered coefficient, after
sign cancellation on the same actual initial interaction. -/
theorem initialEndpoint_bulkOrdered_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) {n : ℕ} (v : Fin n → FieldOccurrence)
    (hv : ∀ i, (v i).1 = 0 ∨ (v i).1 = 1) (z : HexCoord) :
    initialEndpoint_orderedSupport
      (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites)
      (firstBulkFieldTranslation z ∘ v) =
      initialEndpoint_orderedSupport
        (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites) v := by
  by_cases hinj : Function.Injective v
  · have hS : FirstTreePhysicalSupport (Finset.univ.image v) := by
      rintro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hv i
    have hdec (w : Fin n → FieldOccurrence) : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) w Finset.univ = Finset.univ.image w := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have him : Finset.univ.image (firstBulkFieldTranslation z ∘ v) =
        (Finset.univ.image v).image (firstBulkFieldTranslation z) := by
      rw [Finset.image_image]
    unfold initialEndpoint_orderedSupport
    rw [initialEndpoint_orderingSign_transport _ v hinj, hdec, hdec, him,
      initialEndpoint_bulkSignedKernel_translate Q L T D twist ζ radius sites z _ hS]
    have hs := initialEndpoint_transportSign_sq (firstBulkFieldTranslation z) (Finset.univ.image v)
    calc
      _ = initialEndpoint_orderingSign v *
          initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites (Finset.univ.image v) *
            (initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v) *
              initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v)) := by ring
      _ = _ := by rw [hs, mul_one]
  · rw [initialEndpoint_orderedSupport_repeated _ v hinj,
      initialEndpoint_orderedSupport_repeated _ _ (fun h => hinj (Function.Injective.of_comp h))]

end TiltedIsing.Impl.RG
