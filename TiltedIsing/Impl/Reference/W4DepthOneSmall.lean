-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellConservedSmall
public import TiltedIsing.Impl.Reference.W4DepthOneUniform
import Mathlib.Tactic

/-! # The depth-one read on small members

Composition of `packet7W4_depthOneRead_of_conservedSums_uniform` with
`packet7W4_firstShellConservedSums_small`.  Both carry the same guards (`‖g‖ < r` and the
shell-one quartic bound `‖packet7C3ComplexQuartic G 1 g‖ ≤ ε`, the `k = 1` conjunct of `Prefix`), so
the premise `FirstShellConservedSums` of the first is discharged by the second with no premise
beyond those guards: the minima of the two quartic guards, of the two radii and of the two
smallness thresholds `S`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- **The depth-one read on small members, unconditional.**  For members with `s.val ≤ S` (`S`
depending only on the support constant) there are a quartic guard `ε` and a coupling radius `r`,
both before the chart, such that for every chart and every coupling of modulus below `r` whose
first-shell quartic is at most `ε` the depth-one read `ordinaryUVDepthOneRead` of the selected
ordinary endpoint holds. -/
theorem packet7W4_depthOneRead_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
          ‖g‖ < r → ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          ordinaryUVDepthOneRead P i g := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_depthOneRead_of_conservedSums_uniform support hsupport
  obtain ⟨S₂, hS₂, H₂⟩ := packet7W4_firstShellConservedSums_small support hsupport
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs => ?_⟩
  obtain ⟨ε₁, r₁, hε₁, hr₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨ε₂, r₂, hε₂, hr₂, h₂⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨min ε₁ ε₂, min r₁ r₂, lt_min hε₁ hε₂, lt_min hr₁ hr₂, fun i g hg hq => ?_⟩
  exact h₁ i g (hg.trans_le (min_le_left _ _)) (hq.trans (min_le_left _ _))
    (h₂ i g (hg.trans_le (min_le_right _ _)) (hq.trans (min_le_right _ _)))

/-- The previous theorem in the form the consumer `Packet7W1SelectedPhysical` supplies: with
`Prefix` at depth zero (the ball of radius `R ≤ r` and the quartic guard `ε' ≤ ε` for all shells
`k ≤ 1`). -/
theorem packet7W4_depthOneRead_small_prefix (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ (R ε' : ℝ), R ≤ r → ε' ≤ ε →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
          Prefix (packet7C3SelectedChart P i) R ε' g 0 → ordinaryUVDepthOneRead P i g := by
  obtain ⟨S, hS, H⟩ := packet7W4_depthOneRead_small support hsupport
  refine ⟨S, hS, fun W s b P hsS => ?_⟩
  obtain ⟨ε, r, hε, hr, H'⟩ := H W s b P hsS
  refine ⟨ε, r, hε, hr, fun R ε' hR hε' i g hpre => ?_⟩
  have hgR : ‖g‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hpre.1
  exact H' i g (hgR.trans_le hR) ((hpre.2 1 (le_refl _)).trans hε')

end TiltedIsing.Impl.Reference.Packet7R1
