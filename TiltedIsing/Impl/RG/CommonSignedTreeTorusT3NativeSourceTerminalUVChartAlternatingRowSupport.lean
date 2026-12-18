-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Exterior alternation preserves the vanishing of the field-free torus row. -/
theorem physicalT3_uvSmoothAlternatingChartRow_eq_zero_of_degree_lt_two
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m l : ℕ} (w : Fin (m+1) → E)
    (src : Fin l → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (i : PhysicalT3UVChartFibre T w) (hi : i.2.2.2.degree < 2) :
    sourcedJetChartAlternating (torusFirstStepModePeriodLattice T) src 2 κ ρ s hρ hs
      (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i) = 0 := by
  have hz : physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i = 0 := by
    unfold physicalT3_uvSmoothChartRow
    exact dite_eq_right (not_le.mpr hi)
  rw [hz]
  exact map_zero (sourcedJetChartAlternatingCLM
    (torusFirstStepModePeriodLattice T) src κ ρ s hρ hs)

end TiltedIsing.Impl.RG.Packet3
