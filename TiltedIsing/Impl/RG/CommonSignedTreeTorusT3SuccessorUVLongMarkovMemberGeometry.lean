-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovarianceRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import Mathlib.Tactic

/-! # The selected-member geometry premises for the long native Markov bound

The packet member supplies separation, while nonzero integrated diagonal entries lie in the
retained cutoff and therefore see the physical outer cutoff equal to one. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selected packet member discharges the long-native separation and slow-mode premises.
The only chart input is the physical chart exported for this same member and adapted chart. -/
theorem uvPacketMember_longMarkov_geometry
    {Ξ : Type} [TopologicalSpace Ξ]
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O) :
    6 * (P.cut i).cutoff.d.val <
        ‖liquidRootPlus (P.cut i).cutoff.weights - liquidRootMinus (P.cut i).cutoff.weights‖ ∧
      ∀ j, physicalTorusUVIntegratedDiagonal G O 0 j ≠ 0 →
        0 < torusFirstStepActualModeCutoff (P.cut i).cutoff G.twist (G.grid j).2⁻¹ := by
  have hchart : S.family.source.chart = kasteleynFamilyChart i.val := by
    rw [hS]
    rfl
  have hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d := by
    rw [hS]
    have hs₀ : (P.fast i).s₀.val = s.val := rfl
    rw [hs₀]
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) * s.val ≤ P.d
    exact ((congrArg (fun x : ℝ => x * s.val) (P.support_eq i)).trans P.d_eq.symm).le
  have hsep : 6 * (P.cut i).cutoff.d.val <
      ‖liquidRootPlus (P.cut i).cutoff.weights - liquidRootMinus (P.cut i).cutoff.weights‖ := by
    rw [P.cut_eq i]
    exact P.sep i
  refine ⟨hsep, ?_⟩
  intro j hj
  let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O)
  let I := coefficientRgRetainedCutoffModes O 0 (q ∘ G.grid)
  have hzero : ∀ j, j ∉ I → physicalTorusUVIntegratedDiagonal G O 0 j = 0 := by
    intro j hjI
    have houter : adaptedInfraredCutoff O 0 (q (G.grid j)) = 0 := by
      by_contra h
      exact hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) 0 (q (G.grid j)) = 0 := by
      by_contra h
      exact zero_ne_one (houter.symm.trans (movingNativeChart_outer_plateau O 0 _ h))
    change (((adaptedInfraredCutoff O 0 (q (G.grid j)) -
      nativeAdaptedInfraredCutoff (movingNativeChart O) 0 (q (G.grid j)) : ℝ) : ℂ) /
      localDispersion O.shell (G.grid j).1 (q (G.grid j))) = 0
    rw [houter, hn]
    simp
  have hret : j ∈ I := by
    by_contra hnot
    exact hj (hzero j hnot)
  rw [physicalTorusOuterModeCutoff_eq_one_of_retained G S O i.val P.d P.d_pos
    (P.angle i) hchart hscale hO (P.inside i) (P.cut i) (P.cut_eq i) j hret]
  norm_num

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
