-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothOutgoing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVActiveReceiving
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct

/-! # The smooth receiving diagonal on the full outer site map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed smooth image sum equals the original outer site map with
the smooth absorbed diagonal applied. The cutoff in that diagonal already
kills every mode removed by the outer projection. -/
theorem physicalT3_uvSmoothOutgoingVector_eq_outerSiteMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (p : Fin (Fintype.card X[T]) × Fin 2) :
    let μ (i : Fin G.modes) :=
      (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) : ℂ) *
        (physicalTorusUVJetFactor G S O 0 i)⁻¹
    physicalT3UVSmoothOutgoingVector G S O cut r o p =
      physicalTorusFieldDiagonalScaling μ
        (physicalTorusOuterSiteMap G O cut r G.sites (physicalTorusOuterWordVector p)) := by
  intro μ
  let M := physicalTorusFieldDiagonalScaling μ
  let I := coefficientRgRetainedCutoffModes O 0
    (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid)
  have hZero (i : Fin G.modes) (hi : i ∉ I) : μ i = 0 := by
    have hCut : adaptedInfraredCutoff O 0
        (physicalT3NativeMomentum G (movingNativeChart O) i) = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [μ, hCut, Complex.ofReal_zero, zero_mul]
  have hProj : M.comp (G.projection O 0) = M := by
    change M.comp (finiteVolumeActiveModeProjection I) = M
    apply uvGeneratorMap_ext
    · intro i
      rw [LinearMap.comp_apply, finiteVolumeActiveModeProjection_black]
      by_cases hi : i ∈ I
      · rw [if_pos hi]
      · rw [if_neg hi, map_zero, physicalTorusFieldDiagonalScaling_black, hZero i hi, zero_smul]
    · intro i
      rw [LinearMap.comp_apply, finiteVolumeActiveModeProjection_white]
      by_cases hi : i ∈ I
      · rw [if_pos hi]
      · rw [if_neg hi, map_zero, physicalTorusFieldDiagonalScaling_white, hZero i hi, zero_smul]
  rw [physicalT3_outerSiteMap_eq_signedSiteSum G O cut r G.sites p _ o (ho _) ho]
  simp only [physicalT3UVSmoothOutgoingVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  change (∑ w : Fin 2, M _) = (M.comp (G.projection O 0)) _
  rw [hProj, map_sum]

end TiltedIsing.Impl.RG.Packet3
