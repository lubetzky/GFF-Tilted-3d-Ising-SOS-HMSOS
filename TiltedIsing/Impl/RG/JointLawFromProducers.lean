-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JointConvergenceCards
public import TiltedIsing.Impl.RG.HeightCovarianceGlue
import TiltedIsing.Impl.RG.HeightCovarianceFinal

/-! # Joint law from the producers -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

/-- The prescribed-sector law and mixing output, with the chosen law available
to the covariance and cumulant producers. The cold threshold precedes every selected law. -/
structure Packet10SectorLawSelection (F : Family) where
  threshold : ℝ
  threshold_pos : 0 < threshold
  select : ∀ (β : ℝ), threshold ≤ β →
    ∀ (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      {ν : StationaryErgodicLozengeLaw //
        CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
          (coefficientRgSlopeMemSlice F.range hx β) ν ∧ HmsosMixingLozengeLaw ν}

/-- Supplies a dispersion and its height covariance statement on the law. -/
@[expose] def Packet10HeightCovarianceProducer {F : Family}
    (P5 : Packet10SectorLawSelection F) : Prop :=
  ∀ (β : ℝ) (hβ : P5.threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    ∃ AD : HeightTestPlane ≃ₗ[ℝ] HeightTestPlane,
      Packet10HeightCovarianceAt (P5.select β hβ hb x y hx).val AD

/-- Supplies the full annular cumulant statement on the law. -/
@[expose] def Packet10AnnularEdgeSourceCumulantProducer {F : Family}
    (P5 : Packet10SectorLawSelection F) : Prop :=
  ∀ (β : ℝ) (hβ : P5.threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    Packet10AnnularEdgeSourceCumulantAt (P5.select β hβ hb x y hx).val

/-- The edge spectral expansion reduction with the covariance statement as output. -/
theorem packet10_heightCovarianceAt_of_edgeExpansion {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {f : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hf : EdgeSpectralDensity ν f)
    (AD : HeightTestPlane ≃ₗ[ℝ] HeightTestPlane)
    (hexp : EdgeSpectralExpansion (fun p r s => f r s (momentumTorusPoint p)) AD) :
    Packet10HeightCovarianceAt ν AD :=
  packet8HeightCovarianceAt_of_edgeExpansion B hf AD hexp

/-- Assemble all three statements at the law and its common cold threshold. -/
theorem packet10_jointLawCards_of_packetProducers (F : Family) (hF : Admissible F)
    (hP5 : Packet10SectorLawSelection F)
    (hP8 : Packet10HeightCovarianceProducer hP5)
    (hP9 : Packet10AnnularEdgeSourceCumulantProducer hP5) : Packet10JointLawCards F hF := by
  refine ⟨hP5.threshold, hP5.threshold_pos, ?_⟩
  intro β hβ hb x y hx
  let selected := hP5.select β hβ hb x y hx
  obtain ⟨AD, hCov⟩ := hP8 β hβ hb x y hx
  exact ⟨selected.val, selected.property.1, selected.property.2, AD, hCov, hP9 β hβ hb x y hx⟩

end TiltedIsing.Impl.RG.Weak51
