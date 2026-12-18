-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthOneR1State
import Mathlib.Tactic

/-! # The producer form of the sector-one depth-one read

`Packet7W4SectorOneRowsProducer` is the statement a proof of `Packet7W4SectorOneRows` must deliver
for the chosen plane seed (the ordinary zero words), in the shape `∃ S, ∀ small P, ∃ ε₀ r₀, …` of
`packet7W4_depthOneRead_small_prefix`.  It is the marked analogue of `ordinaryUVDepthOneRead` on
small members and has no proof yet (it needs the marked analogue of the first-shell chain).
`packet7W4_selectedPhysicalAtDepthZero_of_remaining_v5` takes it as a hypothesis in place of
`Packet7W4SectorOneRows`. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- **Producer form of `Packet7W4SectorOneRows`** at the plane seed of the ordinary zero words. -/
def Packet7W4SectorOneRowsProducer (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ ε₀ r₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ ∀ (R ε κ ρ : ℝ) (hκ : 0 ≤ κ), R ≤ r₀ → ε ≤ ε₀ →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
      Packet7W4SectorOneRows P i R ε κ ρ hκ seedT
        (fun z => packet7W4OrdinaryZeroWords P i z.1) U V

/-- **W4: the depth-zero instance with `Packet7W4SectorOneRows` replaced by its producer form.**
Under the GMT17 input and `Packet7W4SectorOneRowsProducer support`, the remaining hypotheses are the ordinary
seed data of the chosen torus seed, `Packet7W4DepthZeroWords`, `Packet7W4CenteredPairMassLimit` and
`Packet7W4FullTransferRead`. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v5
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hProd : Packet7W4SectorOneRowsProducer support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ ε₀ r₀ Q₀ κ₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧ 0 < κ₀ ∧ 0 ≤ B₀ ∧
      ∀ (R ε κ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → κ ≤ κ₀ → Q₀ ≤ Q → B₀ ≤ B →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g)
            (packet7W4OrdinaryZeroWords P i g.1)) →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4FullTransferRead P i R ε seedT →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_selectedPhysicalAtDepthZero_of_remaining_v4 support hsupport hPrinted
  obtain ⟨S₂, hS₂, H₂⟩ := hProd
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs ρ hρ => ?_⟩
  obtain ⟨ε₀, r₀, Q₀, κ₀, B₀, h1, h2, h3, h4, h5, H⟩ := H₁ W s b P (hs.trans (min_le_left _ _)) ρ hρ
  obtain ⟨ε₁, r₁, hε₁, hr₁, hOne⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨min ε₀ ε₁, min r₀ r₁, Q₀, κ₀, B₀, lt_min h1 hε₁, lt_min h2 hr₁, h3, h4, h5, ?_⟩
  intro R ε κ e Q B C hκ hC hR hε hRr hεε hκκ hQQ hBB hRlift hCe i seedT U V hSeed hWords hPair hRead
  exact H R ε κ e Q B C hκ hC hR hε (hRr.trans (min_le_left _ _)) (hεε.trans (min_le_left _ _)) hκκ
    hQQ hBB hRlift hCe i seedT U V hSeed hWords
    (hOne R ε κ ρ hκ.le (hRr.trans (min_le_right _ _)) (hεε.trans (min_le_right _ _)) i seedT U V)
    hPair hRead

end TiltedIsing.Impl.Reference.Packet7R1
