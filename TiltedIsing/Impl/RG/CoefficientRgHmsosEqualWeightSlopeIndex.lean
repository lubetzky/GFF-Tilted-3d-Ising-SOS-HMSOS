-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSource

/-! # The symmetric HMSOS family indexed by its physical slope -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge
open scoped Topology

/-- Present the symmetric HMSOS slice at its physical slope. The parameter
is the singleton `{(1, 1)}` and the coefficients and torus shapes are those
of the established HMSOS slice. This presentation is used by the
slope-indexed matched-member predicate (Definition 4.3 [`def:rg-admissible`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] noncomputable def hmsosEqualWeightSlopeSlice : RGAdmissible (ℝ × ℝ) :=
  let F := hmsosEqualWeightFamily.slice 0
  { F with
    parameterRange := {(1, 1)}
    parameterRange_compact := isCompact_singleton
    planarCoefficient := fun β _ => F.planarCoefficient β ()
    torusCoefficient := fun β _ => F.torusCoefficient β ()
    planar_translation_invariant := fun β hβ _ _ => F.planar_translation_invariant β hβ () trivial
    torus_translation_invariant := fun β hβ _ _ => F.torus_translation_invariant β hβ () trivial
    torusWeight_positive := fun β hβ _ _ => F.torusWeight_positive β hβ () trivial
    planarThin := fun β _ => F.planarThin β ()
    planarFat := fun β _ => F.planarFat β ()
    planar_classified := fun β hβ _ _ => F.planar_classified β hβ () trivial
    torusThin := fun β _ => F.torusThin β ()
    torusFat := fun β _ => F.torusFat β ()
    torus_classified := fun β hβ _ _ => F.torus_classified β hβ () trivial
    planarThinEnvelope := fun β _ => F.planarThinEnvelope β ()
    planarFatEnvelope := fun β _ => F.planarFatEnvelope β ()
    torusThinEnvelope := fun β _ => F.torusThinEnvelope β ()
    torusFatEnvelope := fun β _ => F.torusFatEnvelope β ()
    planar_fat_envelope_support := fun β hβ _ _ => F.planar_fat_envelope_support β hβ () trivial
    torus_fat_envelope_support := fun β hβ _ _ => F.torus_fat_envelope_support β hβ () trivial
    planar_envelopes_nonneg := fun β hβ _ _ => F.planar_envelopes_nonneg β hβ () trivial
    planar_coefficient_envelope := fun β hβ _ _ => F.planar_coefficient_envelope β hβ () trivial
    planar_thin_envelope := fun β hβ _ _ => F.planar_thin_envelope β hβ () trivial
    planar_fat_envelope := fun β hβ _ _ => F.planar_fat_envelope β hβ () trivial
    planar_thin_root_count := fun β hβ _ _ => F.planar_thin_root_count β hβ () trivial
    planar_fat_size := fun β hβ _ _ => F.planar_fat_size β hβ () trivial
    planar_fat_shape := fun β hβ _ _ => F.planar_fat_shape β hβ () trivial
    planar_fat_root_count := fun β hβ _ _ => F.planar_fat_root_count β hβ () trivial
    torus_envelopes_nonneg := fun β hβ _ _ => F.torus_envelopes_nonneg β hβ () trivial
    torus_coefficient_envelope := fun β hβ _ _ => F.torus_coefficient_envelope β hβ () trivial
    torus_thin_envelope := fun β hβ _ _ => F.torus_thin_envelope β hβ () trivial
    torus_fat_envelope := fun β hβ _ _ => F.torus_fat_envelope β hβ () trivial
    torus_thin_root_count := fun β hβ _ _ => F.torus_thin_root_count β hβ () trivial
    torus_fat_size := fun β hβ _ _ => F.torus_fat_size β hβ () trivial
    torus_fat_shape := fun β hβ _ _ => F.torus_fat_shape β hβ () trivial
    torus_fat_root_count := fun β hβ _ _ => F.torus_fat_root_count β hβ () trivial
    common_bulk_coefficients := fun β hβ _ _ => F.common_bulk_coefficients β hβ () trivial }

/-- The constant slice presentation preserves the physical temperature and
torus availability, including the cofinal equal-period sequence. -/
theorem hmsosEqualWeightSlopeSlice_activeCofinal :
    (∀ᶠ β : ℝ in atTop, β ∈ hmsosEqualWeightSlopeSlice.betaRange) ∧
    ∃ T : ℕ → RGTorusShape,
      (∀ n, T n ∈ hmsosEqualWeightSlopeSlice.tori) ∧
      Tendsto (fun n => (((T n).scale : ℕ) : ℝ)) atTop atTop := by
  obtain ⟨hβ, T, hT, hlim⟩ := hmsosEqualWeight_activeCofinal
  exact ⟨hβ, T, hT 0, hlim⟩

/-- Forget the slope index in a split of this physical family. All split
data, including the signed finite-torus parts, are definitionally the same. -/
@[expose] def hmsosEqualWeight_unitSplit
    {β : ℝ} {hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ hmsosEqualWeightSlopeSlice.parameterRange}
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ ξ hξ) :
    RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial :=
  { Q with }

/-- The zero-source signed kernel is preserved coefficientwise by the
change of parameter index (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeight_signedKernel_unitSplit
    [LinearOrder FieldOccurrence] {β : ℝ} {hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ hmsosEqualWeightSlopeSlice.parameterRange}
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ HexCoord) (y : ι) :
    movingFirstStepSignedKernel (hmsosEqualWeight_unitSplit Q) K L T c sites y =
      movingFirstStepSignedKernel Q K L T c sites y := rfl

/-- The same change of parameter index preserves the signed source
coefficients, including the coefficient of an individual edge source. -/
theorem hmsosEqualWeight_bulkKernel_unitSplit
    [LinearOrder FieldOccurrence] {β : ℝ} {hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ hmsosEqualWeightSlopeSlice.parameterRange}
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι) :
    movingFirstStepBulkKernel (hmsosEqualWeight_unitSplit Q) K L T sites y =
      movingFirstStepBulkKernel Q K L T sites y := rfl

/-- The free term subtracted from the scale-zero one-edge kernel uses the
same moving covariance and the same physical edge in either presentation. -/
theorem hmsosEqualWeight_bareSingleEdge_slopeSlice
    [LinearOrder FieldOccurrence] (β : ℝ) (ξ : ℝ × ℝ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (y : ι) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (e : TorusFirstTreesPlanarSourceEdge) :
    movingFirstStepBareSingleEdge hmsosEqualWeightSlopeSlice β ξ K y L T sites e =
      movingFirstStepBareSingleEdge (hmsosEqualWeightFamily.slice β) β () K y L T sites e := rfl

end TiltedIsing.Impl.RG
