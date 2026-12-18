-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthUniform
public import TiltedIsing.Impl.RG.DensityWardSampledSeeds
import all TiltedIsing.Impl.RG.DensityWardSampledTerminalPrice

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun PlaneContract
open scoped Topology ENNReal

/-- The signed mixed insertion created by the actual Ward histories has
a quarter-rate birth budget and a geometric price at each later shell. -/
theorem selectedWardSampledEarlierJoinBirth_and_trackPrice
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d κ ρ : ℝ, ∃ K : ℝ≥0∞, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ K < ⊤ ∧
      ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
        let D := packet7C3SelectedChart P i
        ∀ j lag : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
          let X₀ (n : ℤ × ℤ) := (A n 0).1
          let R := nativeReceivingRemainderByTransfer D g w L
          let unit := nativeSourceUnitAtTransfer D g w L
          ∀ (birth : Option ℕ), birth.getD 0 ≤ j →
            let X := match birth with
              | none => sourceRemainderEvolution R 0 j (X₀ - nativeFiniteDensity D g w L 0 • unit 0)
              | some k => sourceRemainderEvolution R k j (unit k)
            ∀ n : ℤ × ℤ,
              let q (l : Fin 2) := if l = 0 then n else -n
              let J := (nativeReceivingPairStep D g L j (A n j).2.1 (X n, 0)).2
              NativeEarlierJoinBirthOnVolume ⟨D, L, hL, 0⟩ j κ ρ q J
                (K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0)) ∧
              ‖earlierJoinTerminalRead D g L (j+1+lag) (A n (j+1+lag)).2.1
                (sourceRemainderEvolution (nativeReceivingTransfer D g L) (j+1) (j+1+lag) J)‖ ≤
                  (K.toReal / 2) * ((9/16 : ℝ)^lag * decay (1/4)^(j-birth.getD 0)) := by
  obtain ⟨d, κ, ρ, K, hd, hκ, hρ, hK, hBirth⟩ :=
    selectedNativeEarlierJoinBirth_and_trackPrice_of_proposition10 support hsupport hPrinted P hs hDisc
  obtain ⟨e, he, hSeed⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  refine ⟨min d e, κ, ρ, K, lt_min hd he, hκ, hρ, hK, ?_⟩
  intro i w g hg hRho D j lag
  obtain ⟨⟨seed, hUV, hBorn⟩, hPrice⟩ :=
    hBirth i w g (ball_subset_ball (min_le_left d e) hg) hRho
  filter_upwards [hUV, hBorn j, hPrice j lag, hSeed i g (ball_subset_ball (min_le_right d e) hg) w w] with
    L hUVL hBornL hPriceL hSeeds
  intro hL a A X₀ R unit birth hb X n q J
  obtain ⟨_, hLim⟩ := hUVL
  obtain ⟨_, _, hLimit⟩ := hSeeds
  have hLeft : X₀ = seed L :=
    nativeUVCalibratedTransferInsertion_limit_unique D g w L (fun m => (hLimit m).1) hLim
  have hRight : (A n 0).2.1 = seed L (-n) := by
    apply (basis _).ext_elem
    intro v
    exact tendsto_nhds_unique ((hLimit n).2.1 v) (hLim (-n) v)
  have hSecond : (A n j).2.1 =
      sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j (seed L) (-n) := by
    rw [nativeReceivingTransferByTransfer_evolution_apply,
      wardAbsorbedMarks_right_eq_nativeReceivingEvolution, hRight]
  let M := K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0)
  have hM : M < ⊤ := ENNReal.mul_lt_top hK (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hJ : NativeEarlierJoinBirthOnVolume ⟨D, L, hL, 0⟩ j κ ρ q J M := by
    dsimp only [J]
    rw [hSecond]
    simp only [X, hLeft]
    exact hBornL hL birth hb n
  refine ⟨hJ, ?_⟩
  refine (hPriceL hL n J (A n (j+1+lag)).2.1 M hM hJ).trans_eq ?_
  simp only [M, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (decay_pos (1/4)).le]
  ring

/-- The first mixed insertion created by the two actual Ward histories
has a signed family with a quarter-rate birth budget. -/
theorem selectedWardSampledEarlierJoinBirth_quarterRate
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d κ ρ : ℝ, ∃ K : ℝ≥0∞, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ K < ⊤ ∧
      ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
        let D := packet7C3SelectedChart P i
        ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
          let X₀ (n : ℤ × ℤ) := (A n 0).1
          let R := nativeReceivingRemainderByTransfer D g w L
          let unit := nativeSourceUnitAtTransfer D g w L
          ∀ (birth : Option ℕ), birth.getD 0 ≤ j →
            let X := match birth with
              | none => sourceRemainderEvolution R 0 j (X₀ - nativeFiniteDensity D g w L 0 • unit 0)
              | some k => sourceRemainderEvolution R k j (unit k)
            ∀ n : ℤ × ℤ,
              let q (l : Fin 2) := if l = 0 then n else -n
              let J := (nativeReceivingPairStep D g L j (A n j).2.1 (X n, 0)).2
              NativeEarlierJoinBirthOnVolume ⟨D, L, hL, 0⟩ j κ ρ q J
                (K * ENNReal.ofReal (decay (1/4))^(j-birth.getD 0)) := by
  obtain ⟨d, κ, ρ, K, hd, hκ, hρ, hK, h⟩ :=
    selectedWardSampledEarlierJoinBirth_and_trackPrice support hsupport hPrinted P hs hDisc
  refine ⟨d, κ, ρ, K, hd, hκ, hρ, hK, ?_⟩
  intro i w g hg hRho D j
  refine (h i w g hg hRho j 0).mono ?_
  intro L hL hPos a A X₀ R unit birth hb X n q J
  exact (hL hPos birth hb n).1

end TiltedIsing.Impl.Reference.Packet7R1
