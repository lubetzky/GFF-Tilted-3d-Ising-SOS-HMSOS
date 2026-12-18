-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector

/-! # Free sector bound on the Route D diagonal tori from KSW16 Theorem 1 -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Transfer

/-- The prescribed counts on the selected torus are attainable and have the slope density. -/
theorem packet6_selectedDiagonalSector_density (F : Family) (hF : Admissible F)
    (β : ℝ) (n a b : ℕ+) (hx : ((a : ℝ) / n, (b : ℝ) / n) ∈ F.K)
    (hd : (n, a, b) ∈ (F.D.slice β).diagonalTori) :
    let T := coefficientRgSelectedDiagonalTorus (F.D.slice β) n a b hd
    let counts := coefficientRgDiagonalCounts n a b
    let ρ := coefficientRgOpenDensityOfSlopes ((a : ℝ) / n) ((b : ℝ) / n) (hF.1.2 _ hx)
    (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) ∧
      ∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T := by
  let T := coefficientRgSelectedDiagonalTorus (F.D.slice β) n a b hd
  have hL := coefficientRgSelectedDiagonalTorus_lattice (F.D.slice β) n a b hd
  refine ⟨coefficientRgDiagonalSector_nonempty n a b hL, fun i => ?_⟩
  rw [coefficientRgCanonicalVolume_eq_torusArea T n a b hL]
  exact (coefficientRgDiagonalCount_div_volume n a b i).symm

/-- The free count-sector partition has a uniform positive coefficient at the
prescribed density on Route D's selected diagonal tori. -/
theorem packet6_selectedDiagonalFreeSector_lower_of_Theorem1Statement
    (F : Family) (hF : Admissible F) (hksw : KSWDraft.Theorem1Statement) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange →
      ∀ (n a b : ℕ+), N ≤ (n : ℕ) →
      ∀ (hx : ((a : ℝ) / n, (b : ℝ) / n) ∈ F.K)
        (hd : (n, a, b) ∈ (F.D.slice β).diagonalTori),
      let T := coefficientRgSelectedDiagonalTorus (F.D.slice β) n a b hd
      let ρ := coefficientRgOpenDensityOfSlopes ((a : ℝ) / n) ((b : ℝ) / n) (hF.1.2 _ hx)
      c * Real.exp (coefficientRgCanonicalVolume T * freeSectorPressure (openDensitySimplexReverse ρ)) ≤
        hmsosTunedFreeSectorPartition ρ T (coefficientRgDiagonalCounts n a b) := by
  let density := fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2
    (hF.1.2 θ.val θ.property)
  have hCompact : IsCompact (Set.range density) := by
    let _ : CompactSpace F.K := isCompact_iff_compactSpace.mp hF.1.1
    exact isCompact_range (packet6SlopeDensityMap_continuousOnSlopesDiag F hF.1)
  obtain ⟨c, hc, N, hFree⟩ :=
    freeSectorPartitionLower hksw (Set.range density) hCompact F.D.shapeConstant
  refine ⟨c, hc, N, fun β hβ n a b hn hx hd => ?_⟩
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  have hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  have hSize : N ≤ (T.scale : ℕ) := by
    rw [coefficientRgSelectedDiagonalTorus_scale D n a b hd]
    exact hn
  obtain ⟨hCounts, hDensity⟩ := packet6_selectedDiagonalSector_density F hF β n a b hx hd
  have hShape := (D.bounded_shape T hT).trans (F.D.shapeConstant_bound β hβ)
  exact hFree T hSize hShape _ hCounts _ ⟨⟨_, hx⟩, rfl⟩ hDensity

end TiltedIsing.Impl.RG.Weak51
