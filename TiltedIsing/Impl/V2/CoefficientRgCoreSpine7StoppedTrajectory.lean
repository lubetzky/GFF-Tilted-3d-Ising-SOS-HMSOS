-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.SelectedDiagonalMass
public import TiltedIsing.Impl.RG.JointLawFromProducers
public import TiltedIsing.Impl.RG.HeightCovarianceTracedOn
public import TiltedIsing.Impl.RG.SectorLawTracedStoppedTrajectoryOn
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
public import TiltedIsing.Impl.RG.SectorLawFromScopedProducersOn
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersStoppedTrajectoryOn
import all TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersStoppedTrajectoryOn
import TiltedIsing.Impl.V2.CoefficientRgCoreFromGMT17

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge
open scoped NNReal
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.V2

/-- Merge the K-scoped stopped trace with the covariance and annular producers
on their common cold range. Route D consumes the selected diagonal mass. -/
theorem coefficientRgCoreV2_of_tracedWorkerProducers_stoppedTrajectoryOn_and_selectedDiagonalMass
    (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input)
    (hP5Inputs : ∀ (F : Family) (hF : Admissible F), Packet10SectorLawStoppedProducerInputsOn F)
    (hCharacter : ∀ D : AdaptedInfraredCutoffData, Packet8UVYNativeCharacterReadout D)
    (hNative : ∀ (F : Family) (hF : Admissible F),
      let P := hP5Inputs F hF
      ∃ m C ρ σ r : ℝ, 0 < m ∧ 0 < C ∧ 0 < σ ∧ 0 < r ∧ r ≤ 1 ∧
        ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧ ∃ β₀ : ℝ,
        ∀ (β : ℝ) (hβ : max (packet10_sectorLawSelection_of_stoppedProducersOn F hF P).threshold β₀ ≤ β)
          (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
          let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
          ∃ M : Packet8TracedCovarianceMemberOn A m C ρ σ,
            Nonempty (Packet8TracedCovarianceInputsOn M r a c K s))
    (hP9 : ∀ (F : Family) (hF : Admissible F), ∃ β₉ : ℝ,
      Packet10AnnularEdgeSourceCumulantProducer
        (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
          (hP5Inputs F hF) β₉))
    (hMass : ∀ (F : Family), Admissible F → SelectedDiagonalMass F) :
    CoefficientRgCoreV2 := by
  intro F hF
  let P := hP5Inputs F hF
  obtain ⟨β₈, hP8⟩ :=
    packet8_heightCovarianceProducer_traced_stoppedTrajectoryOn hP5Inputs hCharacter hNative F hF
  obtain ⟨β₉, hAnnular⟩ := hP9 F hF
  let hP5 := packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P (max β₈ β₉)
  have hCov : Packet10HeightCovarianceProducer hP5 := by
    intro β hβ hb x y hx
    have hcut : β₈ ≤ max β₈ β₉ := le_max_left _ _
    change ∃ AD, Packet10HeightCovarianceAt
      ((packet10_sectorLawSelection_tracedOn F hF P (max β₈ β₉)).select β hβ hb x y hx).val AD
    rw [packet10_sectorLawSelection_traced_law_eq_of_leOn F hF P hcut hβ hb hx]
    exact hP8 β ((max_le_max le_rfl hcut).trans hβ) hb x y hx
  have hCumulants : Packet10AnnularEdgeSourceCumulantProducer hP5 :=
    packet10_annularEdgeSourceCumulantProducer_traced_monoOn F hF P (le_max_right β₈ β₉) hAnnular
  exact TiltedIsing.V2.core_of_cards F hF hBrouwer
    (packet10_jointLawCards_of_packetProducers F hF hP5 hCov hCumulants)
    (hMass F hF) hP hL hPrinted

end TiltedIsing.Impl.RG.Weak51

end
