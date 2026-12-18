-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailStatement
import TiltedIsing.Impl.Transfer.PhysicalGraphEnergy
import TiltedIsing.Impl.Transfer.PhysicalSosHistoryWeights
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Complete SOS histories and physical height atoms

§6.4 [`sec:sos-physical-limit`]. The terminal graph determines the
physical atom, while its two successive sorting images determine both
references and hence its full defect decomposition.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A spin period transports the unique transition of a graph column. -/
theorem sosGraphHeight_of_period {σ : Cube → Bool}
    (hg : IsGraphConfiguration σ) (x y : Square) (δ : ℤ)
    (hp : ∀ k : ℤ, σ (y.1,y.2,k - δ) = σ (x.1,x.2,k)) :
    TiltedIsing.columnHeight σ y = TiltedIsing.columnHeight σ x - δ := by
  let a := TiltedIsing.columnHeight σ x
  let b := TiltedIsing.columnHeight σ y
  have h₀ := hp (a - 1)
  have h₁ := hp a
  rw [hg y, hg x, decide_eq_true (show a - 1 < a by omega)] at h₀
  rw [hg y, hg x, decide_eq_false (show ¬ a < a by omega)] at h₁
  have hl := of_decide_eq_true h₀
  have hu := of_decide_eq_false h₁
  change a - 1 - δ < b at hl
  change ¬ a - δ < b at hu
  change b = a - δ
  omega

variable {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

private theorem history_final_graph
    (h : twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
    IsGraphConfiguration h.finalSurface :=
  graphConfiguration_of_verticalAntitone _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.finalPeriodic) 2) h.finalSos

/-- Send a complete physical-sector two-step history to the periodic height
of its terminal graph, in the matching fiber with the same selected lift. -/
def sosPhysicalMatchingFiberOfHistory
    (h : twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
    PhysicalSosMatchingFiber n Θ₁ Θ₂ M := by
  let S := TiltedIsing.columnHeight h.finalSurface
  have hcfg := Classical.choose_spec h.finalPeriodic
  have hg := graphConfiguration_of_verticalAntitone h.finalSurface
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ hcfg 2) h.finalSos
  have hS : S ∈ fGamma n Θ₁ Θ₂ := by
    intro z
    exact ⟨sosGraphHeight_of_period hg z (z.1 + (n : ℕ), z.2) (Θ₁ : ℕ)
      (fun k => (hcfg.1 (z.1,z.2,k)).1),
      sosGraphHeight_of_period hg z (z.1,z.2 + (n : ℕ)) (Θ₂ : ℕ)
        (fun k => (hcfg.1 (z.1,z.2,k)).2)⟩
  have hspin : occupiedCubeConfiguration S = h.finalSurface := by
    funext c
    exact (hg (c.1,c.2.1) c.2.2).symm
  refine ⟨⟨S, hS⟩, ?_⟩
  apply physicalSosHeight_eq_of_graph_eq
  change occupiedCubeConfiguration (physicalSosT1Height (physicalSosT2Height S)) =
    occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2)
  rw [(SosSorting.physicalSosSorting_configurations n Θ₁ Θ₂ S hS).2,
    hspin, h.innerTetris, h.outerTetris]
  exact diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂ M.1 M.2

/-- The atom map preserves the terminal spin and the exact intermediate spin. -/
theorem sosPhysicalMatchingFiberOfHistory_spins
    (h : twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
    occupiedCubeConfiguration (sosPhysicalMatchingFiberOfHistory M h).1.1 = h.finalSurface ∧
    occupiedCubeConfiguration (physicalSosT2Height (sosPhysicalMatchingFiberOfHistory M h).1.1) =
      h.intermediate := by
  have hs : occupiedCubeConfiguration (sosPhysicalMatchingFiberOfHistory M h).1.1 =
      h.finalSurface := by
    funext c
    exact (history_final_graph M h (c.1,c.2.1) c.2.2).symm
  refine ⟨hs, ?_⟩
  rw [(SosSorting.physicalSosSorting_configurations n Θ₁ Θ₂ _
    (sosPhysicalMatchingFiberOfHistory M h).1.2).1, hs, h.innerTetris]

/-- Distinct complete histories in a matching fiber give distinct physical atoms. -/
theorem sosPhysicalMatchingFiberOfHistory_injective :
    Function.Injective (sosPhysicalMatchingFiberOfHistory M) := by
  intro h k he
  have hh := sosPhysicalMatchingFiberOfHistory_spins M h
  have hk := sosPhysicalMatchingFiberOfHistory_spins M k
  rw [he] at hh
  exact sosSmallLocality_history_eq_of_surfaces_eq h k
    (hh.2.symm.trans hk.2) (hh.1.symm.trans hk.1)

/-- The exact Gibbs weight on each image atom is the complete two-stage
Boltzmann weight on the marked-history carrier. -/
theorem sosPhysicalMatchingFiberOfHistory_weight (β : ℝ)
    (h : twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
    physicalSosHeightWeight β (sosPhysicalMatchingFiberOfHistory M h).1 =
      Real.exp (-β * h.excess) := by
  let S := sosPhysicalMatchingFiberOfHistory M h
  let H := physicalSosT2Height S.1.1
  let φ := diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
  have hspins := sosPhysicalMatchingFiberOfHistory_spins M h
  have hφ : (sosPhysicalImageReference M).1 = occupiedCubeConfiguration φ :=
    diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂ M.1 M.2
  have harea (u : ℤ × ℤ → ℤ) : (TiltedIsing.isingEnergy n (occupiedCubeConfiguration u) : ℝ) =
      (physicalSosArea n u : ℝ) := by
    exact_mod_cast physicalGraph_isingEnergy n u
  rw [physicalSosMatchingFiber_weight β M S, ← Real.exp_add]
  unfold twoStepHistory.excess
  rw [← hspins.1, ← hspins.2, hφ, harea, harea, harea]
  unfold physicalSosE1 physicalSosE2
  push_cast
  congr 1
  ring

end
end TiltedIsing.Impl.Transfer
end
