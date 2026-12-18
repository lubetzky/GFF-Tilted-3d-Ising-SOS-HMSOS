-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTracedStoppedTrajectoryOn
public import TiltedIsing.Impl.RG.HeightCovarianceTracedOn
import all TiltedIsing.Impl.RG.HeightCovarianceTracedOn

/-! # Covariance on the traced law -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer
open scoped NNReal Topology

/-- Uniform cold constants precede the cutoff for the covariance inputs. Above
the raised threshold the character and spectral reductions apply to the trace. -/
theorem packet8_heightCovarianceProducer_traced_stoppedTrajectoryOn
    (hP5Inputs : ∀ (F : Family), Admissible F → Packet10SectorLawStoppedProducerInputsOn F)
    (hCharacter : ∀ D : AdaptedInfraredCutoffData, Packet8UVYNativeCharacterReadout D)
    (hNative : ∀ (F : Family) (hF : Admissible F),
      let P := hP5Inputs F hF
      ∃ m C ρ σ r : ℝ, 0 < m ∧ 0 < C ∧ 0 < σ ∧ 0 < r ∧ r ≤ 1 ∧
        ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧ ∃ β₀ : ℝ,
        ∀ (β : ℝ) (hβ : max (packet10_sectorLawSelection_of_stoppedProducersOn F hF P).threshold β₀ ≤ β)
          (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
          let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
          ∃ M : Packet8TracedCovarianceMemberOn A m C ρ σ,
            Nonempty (Packet8TracedCovarianceInputsOn M r a c K s)) :
    ∀ (F : Family) (hF : Admissible F), ∃ β₀ : ℝ,
      Packet10HeightCovarianceProducer
        (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF (hP5Inputs F hF) β₀) := by
  intro F hF
  obtain ⟨m, C, ρ, σ, r, hm, _, _, hr, hr1, a, c, K, s, _, β₀, hmember⟩ := hNative F hF
  refine ⟨β₀, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF (hP5Inputs F hF) β₀ hβ hb hx
  obtain ⟨M, ⟨I⟩⟩ := hmember β hβ hb x y hx
  obtain ⟨f, hf, _⟩ := exists_edgeSpectralDensity _ I.bulk
  have huv : Packet8GaussianUVInputMeasured A.trajectory.native :=
    ⟨packet8UVScalarJointAnalytic_finiteCutoff _,
      packet8UVYBoundAndLimits_of_nativeCharacterReadout _ (hCharacter _)⟩
  obtain ⟨hSeries, hShell, hUV⟩ := I.lattice I.corrected
  have hExpansion := packet8_edgeSpectralExpansion_of_inputs hf A.matched M.density
    M.readsNative hm M.edgeWeight_lower (M.cold_small.trans_le (min_le_left _ _))
    (M.density.coupling_small.trans_lt (M.cold_small.trans_le (min_le_right _ _)))
    hr hr1 I.ward (I.uv_multiplier huv) I.plane_readout I.marked_comparison hSeries hShell hUV
  exact ⟨_, packet10_heightCovarianceAt_of_edgeExpansion I.bulk hf _ hExpansion⟩

end TiltedIsing.Impl.RG.Weak51
