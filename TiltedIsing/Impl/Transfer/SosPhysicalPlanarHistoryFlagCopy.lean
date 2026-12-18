-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryColumnFlags
public import TiltedIsing.Impl.Sos.PlanarHistoryContributingPeriodic

/-! # The two code flags on an embedded periodic chart -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The chart copy preserves both stage flags of a complete contributing
history at each cube in the embedding neighborhood. The normalized
code is restored on the actual reference before evaluating it. -/
theorem sosPlanarNormalizedHistoryCode_stageFlags_of_periodicCopy
    {n a b : ℕ+} {L U : Fin 3 → ℤ} {β : ℝ}
    (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (B : SosEnlargedCoefficientScales n a b β)
    (P : Finset (HexVertex × HexVertex)) (hP : (P : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ P},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (o : DiagonalPoint) (r : ℝ)
    (hb : ∀ e ∈ P, periodDistance true (triangleCenter e.1) o ≤ r ∧
      periodDistance true (triangleCenter e.2) o ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (d : SosPlanarContributingHistory (planarHistory_reference φ hφ) β P)
    (c : Cube) (hc : c ∈ G.neighborWindow) :
    let k := (G.contributingEquiv φ hφ β B P hP hbox B.historyLength_gt_one B.radiusLower o r hb hn d).1
    ((sosPlanarHistoryCode P d.1).normalize (planarHistory_reference φ hφ)).stageFlags
        (planarHistory_reference φ hφ) c =
      (decide (k.intermediate c ≠ φ.1 c), decide (k.finalSurface c ≠ k.intermediate c)) := by
  dsimp only
  rw [sosPlanarHistoryCode_stageFlags]
  let W := planarHistory_boxWindow L U
  let t := (planarHistory_contributingBoxEquiv (planarHistory_reference φ hφ)
    β B.radiusLower P L U hbox d).1
  let a₀ := planarHistory_localize φ W hφ t
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  have hmid :
      (LocalCopy.copy π f W a₀.intermediate).1 (π c) = d.1.intermediate.1 c :=
    LocalCopy.copy_on_neighborhood π f W G.window_subset G.physical_injective a₀.intermediate hc
  have hfinal :
      (LocalCopy.copy π f W a₀.finalState).1 (π c) = d.1.finalState.1 c :=
    LocalCopy.copy_on_neighborhood π f W G.window_subset G.physical_injective a₀.finalState hc
  change (decide (d.1.intermediate.1 c ≠ φ.1 c),
      decide (d.1.finalState.1 c ≠ d.1.intermediate.1 c)) =
    (decide ((LocalCopy.copy π f W a₀.intermediate).1 (π c) ≠ φ.1 c),
      decide ((LocalCopy.copy π f W a₀.finalState).1 (π c) ≠
        (LocalCopy.copy π f W a₀.intermediate).1 (π c)))
  rw [hmid, hfinal]

end
end TiltedIsing.Impl.Transfer
end
