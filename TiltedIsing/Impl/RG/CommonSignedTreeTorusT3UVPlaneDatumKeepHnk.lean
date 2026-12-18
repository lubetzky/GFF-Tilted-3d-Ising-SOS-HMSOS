-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassNotKept
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
import Mathlib.Tactic

/-! # The far-or-oversize hypothesis of the plane difference mass from the owner ball

`uvPlaneDatum_diffMass_le_of_notKept` carries the hypothesis `hnk`: an input of `A` outside `Zs`
and of nonzero amplitude has a support vertex at distance at least `ρ + 6 R` from the centre `c₀`
(in the mode coordinates), or at least `N` edges. For the kept predicate `UVSectionKeep` of the
owner ball with centre `c₀ = torusFirstStepModeCoordinates root`, `ρ + 6 R` below a
quarter of the systole minus one and `N = cstar * scale`, this is the property
`uvSectionKeep_notKept_farOrOversize`, after three identifications: a free source has zero
amplitude, the edge count of a pattern is its size, and the mode coordinate map is a reflection.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge PhysicalT3Successor

/-- The mode coordinate map is a reflection: it preserves the length of a displacement. -/
theorem firstIntegrationLatticeLength_modeCoordinates_sub (x y : HexCoord) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y) =
      momentumNorm (rgIntegerDisplacement (x - y)) := by
  simp only [firstIntegrationLatticeLength, momentumNorm, rgIntegerDisplacement,
    torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_sub, Prod.snd_sub,
    Int.cast_sub, Int.cast_neg]
  congr 1
  ring

/-- A free source has zero amplitude at the empty list of marked edges. -/
theorem vacuumPlanarAllocatedAmplitude_free_nil {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    {P : TorusFirstTreesPlanarInput} (hP : ∃ e, P = .inr e) :
    vacuumPlanarAllocatedAmplitude D β ξ weights P [] = 0 := by
  obtain ⟨e, rfl⟩ := hP
  simp [vacuumPlanarAllocatedAmplitude]

/-- **The hypothesis `hnk` of `uvPlaneDatum_diffMass_le_of_notKept` for the kept predicate of the
owner ball.** If every input of `A` that is kept lies in `Zs`, and `ρ + 6 R` is at most a quarter
of the systole minus one, then an input of `A` outside `Zs` and of nonzero amplitude has a support
vertex at distance at least `ρ + 6 R` from `torusFirstStepModeCoordinates root`, or at least
`cstar * scale` edges. -/
theorem uvSection_hnk {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (T : RGTorusShape) (root : HexCoord)
    (A Zs : Finset TorusFirstTreesPlanarInput)
    (hZs : ∀ P ∈ A, UVSectionKeep D T root P → P ∈ Zs) (ρ R : ℝ)
    (hR : ρ + 6 * R ≤ vacuumTreeSystole T / 4 - 1) :
    ∀ P ∈ A, P ∉ Zs → vacuumPlanarAllocatedAmplitude D β ξ weights P [] ≠ 0 →
      (∃ a ∈ P.support, ρ + 6 * R ≤ firstIntegrationLatticeLength
          (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates root)) ∨
        D.cstar * (T.scale : ℝ) ≤ (P.edges.card : ℝ) := by
  intro P hPA hPZ hamp
  have hnk : ¬ UVSectionKeep D T root P := fun hk => hPZ (hZs P hPA hk)
  rcases uvSectionKeep_notKept_farOrOversize (D := D) (T := T) (root := root) P hnk with
    hfree | ⟨x, hx, hxb⟩ | ⟨A', rfl, hbig⟩
  · exact absurd (vacuumPlanarAllocatedAmplitude_free_nil D β ξ weights hfree) hamp
  · left
    refine ⟨x, hx, ?_⟩
    rw [firstIntegrationLatticeLength_modeCoordinates_sub]
    have := mem_uvSectionBall (T := T) (root := root) (v := x)
    have h2 : ¬ momentumNorm (rgIntegerDisplacement (x.1 - root)) <
        vacuumTreeSystole T / 4 - 1 := fun h => hxb (this.mpr h)
    linarith [not_lt.mp h2]
  · right
    change D.cstar * (T.scale : ℝ) ≤ ((rgPlanarPatternEdges A').card : ℝ)
    rw [rgPlanarPatternEdges_card]
    exact hbig

end TiltedIsing.Impl.RG.Packet3
