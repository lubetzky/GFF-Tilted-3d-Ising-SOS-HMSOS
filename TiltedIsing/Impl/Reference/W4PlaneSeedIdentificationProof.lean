-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SectorZeroRows
import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import Mathlib.Tactic

/-! # The plane-seed identification clause by choice of the seed

`Packet7W4PlaneSeedIdentification` constrains only the plane seed `seedP`; it holds for
`seedP z := packet7W4OrdinaryZeroWords P i z`, the centered zero-source word of the selected ordinary
UV orders with the shell kinetic readout.  This choice is compatible with the ordinary seed data
of the UV producer: the plane word of
`selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits` is this word. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

/-- **The plane-seed identification holds for the ordinary zero words.** -/
theorem packet7W4_planeSeedIdentification (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R : ℝ) :
    Packet7W4PlaneSeedIdentification P i R
      (fun z => packet7W4OrdinaryZeroWords P i z.1) :=
  fun _ _ => rfl

/-- **The ordinary seed data holds for the ordinary zero words.**  For every degree weight
`ρ ≥ 1` there are a radius `d`, a constant `C` and a coupling threshold `κ₀`, before the chart, such
that for `‖g‖ < d` and `0 < κ ≤ κ₀` some torus seed `seedT` has the ordinary seed data with the plane
seed `packet7W4OrdinaryZeroWords P i g`: the identification clause and the seed data are
compatible. -/
theorem packet7W4_exists_seedData_ordinaryZeroWords (P : VacuumPacketOneMember W support s b)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g seedT
            (packet7W4OrdinaryZeroWords P i g) := by
  obtain ⟨d, C, κ₀, hd, hC, hκ₀, H⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P ρ hρ
  refine ⟨d, C, κ₀, hd, hC, hκ₀, fun i g hg κ hκ hκκ => ?_⟩
  obtain ⟨U, V, ⟨hV0, -⟩, hRows, hMassT, hMassP, hCmp⟩ := H i g hg κ hκ hκκ
  have hV : V = packet7W4OrdinaryZeroWords P i g := by
    funext m
    fin_cases m
    · exact hV0
    · funext l
      exact PEmpty.elim l
  subst hV
  exact ⟨U, hRows, hMassT, hMassP, hCmp⟩

/-- **Torus seeds with the ordinary seed data on the whole disc.**  Choosing `seedT g` for each
`g` of the disc `ball 0 R`, `R ≤ d`, the ordinary seed data holds for the pair `(seedT, seedP)` with
`seedP` the ordinary zero words (so that `packet7W4_planeSeedIdentification` applies to the same
`seedP`). -/
theorem packet7W4_exists_seedT_withData (P : VacuumPacketOneMember W support s b)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (R κ : ℝ), R ≤ d → 0 < κ → κ ≤ κ₀ →
        ∃ seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
            NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
            Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g)
              (packet7W4OrdinaryZeroWords P i g.1) := by
  obtain ⟨d, C, κ₀, hd, hC, hκ₀, H⟩ := packet7W4_exists_seedData_ordinaryZeroWords P ρ hρ
  refine ⟨d, C, κ₀, hd, hC, hκ₀, fun i R κ hR hκ hκκ => ?_⟩
  have h : ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, ∃ T : ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
      Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 T (packet7W4OrdinaryZeroWords P i g.1) :=
    fun g => H i g.1 ((mem_ball_zero_iff.mp g.property).trans_le hR) κ hκ hκκ
  choose seedT hseedT using h
  exact ⟨seedT, hseedT⟩

end TiltedIsing.Impl.Reference.Packet7R1
