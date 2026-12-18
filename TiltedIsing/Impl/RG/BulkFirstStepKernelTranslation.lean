-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
public import TiltedIsing.Impl.RG.FirstTreesGlobalConvergence
import Mathlib.Tactic

/-! # Translation covariance of the full unrestricted kernel sums

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The output enumeration is transported along with its
physical sites. This is the exterior-algebra meaning of translation
covariance, with every fermionic ordering sign retained.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

theorem firstBulkWindowOutput_translate (z : HexCoord) (sites : ℕ ≃ HexCoord)
    (n : ℕ) (j : Fin (2*n)) :
    firstTreeWindowOutput (firstBulkSitesTranslation z sites) n j =
      firstBulkFieldTranslation z (firstTreeWindowOutput sites n j) := by
  unfold firstTreeWindowOutput
  split_ifs <;> rfl

theorem firstBulkWindowLabels_translate (z : HexCoord) (sites : ℕ ≃ HexCoord)
    (n : ℕ) (S : Finset FieldOccurrence) :
    firstTreeWindowLabels (firstBulkSitesTranslation z sites) n
      (S.image (firstBulkFieldTranslation z)) = firstTreeWindowLabels sites n S := by
  ext j
  simp only [firstTreeWindowLabels,Finset.mem_preimage,firstBulkWindowOutput_translate,
    Finset.mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (firstBulkFieldTranslation z).injective he ▸ hx
  · intro hx
    exact ⟨_,hx,rfl⟩

theorem firstBulkPhysicalSupport_translate (z : HexCoord) (S : Finset FieldOccurrence) :
    FirstTreePhysicalSupport (S.image (firstBulkFieldTranslation z)) ↔
      FirstTreePhysicalSupport S := by
  simp only [FirstTreePhysicalSupport,Finset.forall_mem_image]
  rfl

theorem firstBulkSupportWindowSize_translate (z : HexCoord) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) :
    firstTreeSupportWindowSize (firstBulkSitesTranslation z sites)
      (S.image (firstBulkFieldTranslation z)) = firstTreeSupportWindowSize sites S := by
  simp [firstTreeSupportWindowSize,Finset.sup_image,Function.comp_def,
    firstBulkSitesTranslation,firstBulkFieldTranslation]

/-- The exact logarithmic summand transports every repeated input and
every remaining field, including its factorial symmetry factor. -/
theorem firstBulkCanonicalSeriesTerm_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    firstTreeCanonicalSourceSeriesTerm Q L' T' D twist ζ radius c
      (fun j => site j + firstBulkFourierShift z) (firstBulkTupleTranslation z i) =
      firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i := by
  change (_ : ℂ) • firstTreeCanonicalSourceCumulant Q L' T' D twist ζ radius c
    (fun j => site j + firstBulkFourierShift z)
    (fun v => firstBulkInputTranslation z (i.2 v)) = _
  rw [firstBulkCanonicalSourceCumulant_translate Q L L' T T' D twist ζ radius c site z
    i.2 (fun v => firstBulkInputTranslation z (i.2 v))
    (fun v => firstBulkTranslatePattern_set z (i.2 v).1) (fun _ => rfl)]
  rfl

theorem firstBulkSourceWindowCoefficient_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ HexCoord) (n : ℕ) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    firstTreeSourceWindowCoefficient Q L' T' D twist ζ radius c
      (firstBulkSitesTranslation z sites) n (firstBulkTupleTranslation z i)
      (S.image (firstBulkFieldTranslation z)) =
      firstTreeSourceWindowCoefficient Q L T D twist ζ radius c sites n i S := by
  unfold firstTreeSourceWindowCoefficient
  rw [firstBulkWindowLabels_translate]
  change (monomialBasis n).coord (firstTreeWindowLabels sites n S)
    (firstTreeCanonicalSourceSeriesTerm Q L' T' D twist ζ radius c
      (fun j => firstTreeWindowSite sites n j + firstBulkFourierShift z)
      (firstBulkTupleTranslation z i)) = _
  rw [firstBulkCanonicalSeriesTerm_translate]

/-- Every actual complex global summand is translation covariant;
this includes nonphysical supports, whose coefficients are zero. -/
theorem firstBulkSourceGlobalCoefficient_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ HexCoord) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    firstTreeSourceGlobalCoefficient Q L' T' D twist ζ radius c
      (firstBulkSitesTranslation z sites) (firstBulkTupleTranslation z i)
      (S.image (firstBulkFieldTranslation z)) =
      firstTreeSourceGlobalCoefficient Q L T D twist ζ radius c sites i S := by
  simp only [firstTreeSourceGlobalCoefficient,firstBulkPhysicalSupport_translate,
    firstBulkSupportWindowSize_translate]
  split_ifs
  · exact firstBulkSourceWindowCoefficient_translate Q L L' T T' D twist ζ radius c
      sites _ z i S
  · rfl

/-- Translation covariance of the actual unrestricted zero-source
effective kernel, after summing all labelled input tuples. No envelope
or assumed equality of kernels appears as a premise. -/
theorem firstBulkSourceEffectiveKernel_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (z : HexCoord) (S : Finset FieldOccurrence) :
    firstTreeSourceEffectiveKernel Q L' T' D twist ζ radius
      (firstBulkSitesTranslation z sites) (S.image (firstBulkFieldTranslation z)) =
      firstTreeSourceEffectiveKernel Q L T D twist ζ radius sites S := by
  unfold firstTreeSourceEffectiveKernel firstTreeEffectiveKernel
  rw [← (firstBulkTupleTranslation z).tsum_eq]
  apply tsum_congr
  intro i
  exact firstBulkSourceGlobalCoefficient_translate Q L L' T T' D twist ζ radius 1 sites z i S

end TiltedIsing.Impl.RG
