-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.Impl.Reference.W4SectorZeroRows
public import TiltedIsing.Impl.Reference.W4OutgoingDensityFloor
public import TiltedIsing.Impl.Reference.W4MarkedSumsZeroRaw
public import TiltedIsing.Impl.Reference.W4SectorOneCalibrationProof
public import TiltedIsing.Impl.Reference.W4PlaneSeedIdentificationProof
import TiltedIsing.Impl.Reference.W4DepthOneSmall
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.Reference.NativeCoefficientGuardedSeed
import Mathlib.Tactic

/-! # The depth-zero instance with every proven producer plugged in

`packet7W4_selectedPhysicalAtDepthZero_of_remaining_v2` composes the proven producers of the
depth-zero clauses of `Packet7W1SelectedPhysical` (the depth-one read and the sector-zero rows, the
shell-one quartic clause, the raw shell-zero marked sums, the combined-seed plane masses, the
depth-one coefficient lift and the marked center restore).  Its remaining hypotheses are the clauses
without a producer, together with the ordinary seed data of the chosen seeds. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- **W4: the depth-zero instance of `Packet7W1SelectedPhysical`, all proven producers plugged
in.** Under the printed trajectory input, for members with `s.val ≤ S` and every degree
weight `ρ ≥ 1` there are thresholds `ε₀ r₀ Q₀ κ₀ B₀` such that for `R ≤ r₀`, `ε ≤ ε₀`, `κ ≤ κ₀`,
`Q₀ ≤ Q`, `B₀ ≤ B`, `R` below the radius of the selected coefficient lift and `C * R ≤ e`, every
chart `i` and all seeds and words satisfying the ordinary seed data and the open clauses
`Packet7W4DepthOneR1State`, `Packet7W4PlaneSeedIdentification`, `Packet7W4DepthZeroWords`,
`Packet7W4SectorOneRows`, `Packet7W4CenteredPairMassLimit`, `Packet7W4FullTransferRead` and
`Packet7W4SectorOneCalibration`, the depth-zero instance holds. Discharged inside:
`Packet7W4MarkedSumsZero` (`packet7W4_markedSumsZero_uniform`), `Packet7W4SectorZeroRows`
(`packet7W4_sectorZeroRows_of_depthOneRead`) and `Packet7W4CombinedSeedPlaneMass`
(`packet7W4_combinedSeedPlaneMassProp`). -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v2
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ ε₀ r₀ Q₀ κ₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧ 0 < κ₀ ∧ 0 ≤ B₀ ∧
      ∀ (R ε κ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → κ ≤ κ₀ → Q₀ ≤ Q → B₀ ≤ B →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g)) →
        Packet7W4DepthOneR1State P i R ε →
        Packet7W4PlaneSeedIdentification P i R seedP →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V →
        Packet7W4SectorOneRows P i R ε κ ρ hκ.le seedT seedP U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT seedP U V →
        Packet7W4FullTransferRead P i R ε seedT → Packet7W4SectorOneCalibration P i R ε →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT seedP U V := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_depthOneRead_small_prefix support hsupport
  obtain ⟨S₂, hS₂, H₂⟩ := packet7W4_firstQuarticClause_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs ρ hρ => ?_⟩
  obtain ⟨ε₁, r₁, hε₁, hr₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨r₂, Q₂, hr₂, hQ₂, h₂⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  obtain ⟨r₃, hr₃, hMS⟩ := packet7W4_markedSumsZero_uniform P hsupport
  obtain ⟨κ₀, d, B₀, hκ₀, hd, hB₀, hMassP⟩ := packet7W4_combinedSeedPlaneMassProp P ρ hρ
  refine ⟨ε₁, min (min r₁ r₂) (min r₃ d), Q₂, κ₀, B₀, hε₁,
    lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hd), hQ₂, hκ₀, hB₀, ?_⟩
  intro R ε κ e Q B C hκ hC hR hε hRr hεε hκκ hQQ hBB hRlift hCe i seedT seedP U V hSeed hR1 hId
    hWords hOne hPair hRead hCal g hpre
  have hRr₁ : R ≤ r₁ := hRr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRr₂ : R ≤ r₂ := hRr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRr₃ : R ≤ r₃ := hRr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRd : R ≤ d := hRr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgR : ‖g.1‖ < R := mem_ball_zero_iff.mp g.property
  have hSeed' := hSeed g hpre
  have hmass := hMassP i R ε κ B hRd hκκ hBB seedP g hpre
  have hread : ∀ g : ℂ, Prefix (packet7C3SelectedChart P i) R ε g 0 → ordinaryUVDepthOneRead P i g :=
    fun g hpre => h₁ R ε hRr₁ hεε i g hpre
  have hZero := packet7W4_sectorZeroRows_of_depthOneRead P i R ε κ ρ hκ.le seedT seedP U V hread
  dsimp only at hmass
  refine ⟨⟨hmass.1, hmass.2, hread g.1 hpre, hSeed'⟩, ?_⟩
  refine packet7W4_atDepthZero_of_parts P i R ε κ ρ e Q C hκ.le (zero_le_one.trans hρ) seedT seedP
    U V g hpre hSeed' ((mul_le_mul_of_nonneg_left hgR.le hC).trans hCe) ?_ ?_ hR1
    (hMS i R ε hRr₃) hId hZero hOne hPair hWords hRead hCal
  · exact packet7W4_nativeCoefficientLift_of_selectedRadius P i _
      (fun g ε hε => (packet7R1NativeFirstInput_coefficientLiftAt P).choose_spec.2 i g ε hε)
      R ε hR hε hRlift g.1
  · exact fun k hk => (h₂ i g.1 (hgR.trans_le hRr₂) k hk).trans
      (mul_le_mul_of_nonneg_right hQQ (norm_nonneg _))

/-- **W4: the depth-zero instance, with the calibration and the plane-seed identification also
discharged.** The plane seed is fixed to the ordinary zero words
(`packet7W4_planeSeedIdentification`); the ordinary seed data for such a pair is satisfiable
(`packet7W4_exists_seedT_withData`). Remaining hypotheses: the GMT17 input, the ordinary seed data of
the chosen torus seed, `Packet7W4DepthOneR1State`, `Packet7W4DepthZeroWords`,
`Packet7W4SectorOneRows`, `Packet7W4CenteredPairMassLimit` and `Packet7W4FullTransferRead`. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v3
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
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
        Packet7W4DepthOneR1State P i R ε →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4SectorOneRows P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4FullTransferRead P i R ε seedT →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V := by
  obtain ⟨S, hS, H⟩ := packet7W4_selectedPhysicalAtDepthZero_of_remaining_v2 support hsupport hPrinted
  refine ⟨S, hS, fun W s b P hs ρ hρ => ?_⟩
  obtain ⟨ε₀, r₀, Q₀, κ₀, B₀, h1, h2, h3, h4, h5, H'⟩ := H W s b P hs ρ hρ
  refine ⟨ε₀, r₀, Q₀, κ₀, B₀, h1, h2, h3, h4, h5, ?_⟩
  intro R ε κ e Q B C hκ hC hR hε hRr hεε hκκ hQQ hBB hRlift hCe i seedT U V hSeed hR1 hWords hOne
    hPair hRead
  exact H' R ε κ e Q B C hκ hC hR hε hRr hεε hκκ hQQ hBB hRlift hCe i seedT
    (fun z => packet7W4OrdinaryZeroWords P i z.1) U V hSeed hR1
    (packet7W4_planeSeedIdentification P i R) hWords hOne hPair hRead
    (packet7W4_sectorOneCalibration P i R ε)

end TiltedIsing.Impl.Reference.Packet7R1
