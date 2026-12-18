-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAdmissible
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation

/-! # The HMSOS family on the parameter space of the coefficient theorem

Theorem 5.1 [`thm:coefficient-rg`]; §6.3.1 [`sec:hmsos-reconstruction`]. The slopes select the sector.
The HMSOS coefficient itself is independent of the limiting slope parameter.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
noncomputable section

/-- Index the unit-parameter HMSOS family by the compact slope set used in K2. -/
def hmsosCoefficientRgFamily (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGAdmissible (ℝ × ℝ) :=
  let F := hmsosRgAdmissible K hK
  { F with
    parameterRange := K
    parameterRange_compact := hK.1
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

end
end TiltedIsing.Impl.Transfer
end
