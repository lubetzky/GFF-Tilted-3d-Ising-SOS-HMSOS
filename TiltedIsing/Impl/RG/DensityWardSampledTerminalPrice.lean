-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledSeeds
public import TiltedIsing.Impl.RG.DensityTransferSelectedTerminalRate

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

private theorem nativeReceivingTransferByTransfer_evolution_apply
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) (n : ℤ × ℤ) (j : ℕ) :
    sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j X n =
      sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (X n) := by
  induction j with
  | zero => simp only [sourceRemainderEvolution, LinearMap.id_apply]
  | succ j ih =>
    simp only [sourceRemainderEvolution, ite_eq_left (Nat.zero_le j), LinearMap.comp_apply]
    change nativeReceivingTransfer D g L j
      (sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j X n) = _
    rw [ih]

/-- The terminal contribution with two separate incoming labels has the
quarter-rate price on the actual Ward singleton seeds, uniformly in
the opposite transfers and the initial or local-birth column. -/
theorem selectedWardSampledTerminal_and_orders_quarterRate
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧
      ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
        let D := packet7C3SelectedChart P i
        ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
          let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
          let X₀ (n : ℤ × ℤ) := (A n 0).1
          let R := nativeReceivingRemainderByTransfer D g w L
          let unit := nativeSourceUnitAtTransfer D g w L
          ∀ (birth : Option ℕ), birth.getD 0 ≤ j →
            let X := match birth with
              | none => sourceRemainderEvolution R 0 j (X₀ - nativeFiniteDensity D g w L 0 • unit 0)
              | some k => sourceRemainderEvolution R k j (unit k)
            ∀ n, (‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j
                (A n j).2.1 (X n, 0))‖ ≤ K * decay (1/4) ^ (j - birth.getD 0)) ∧
            (∀ r, ‖nativeReceivingSeparateTerminalOrder D g L j r (X n) (A n j).2.1‖ ≤
              K * decay (1/4) ^ (j - birth.getD 0) * (1/2 : ℝ)^r) ∧
            HasSum (fun r => nativeReceivingSeparateTerminalOrder D g L j r (X n) (A n j).2.1)
              (((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (A n j).2.1 (X n, 0))) := by
  obtain ⟨d, K, hd, hK, hBound⟩ :=
    selectedNativeTerminalJoin_and_orders_quarterRate_of_proposition10 support hsupport hPrinted P hs hDisc
  obtain ⟨e, he, hSeed⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  refine ⟨min d e, K, lt_min hd he, hK, ?_⟩
  intro i w g hg hRho D j
  obtain ⟨X, hUV, hPrice⟩ := hBound i w g (ball_subset_ball (min_le_left d e) hg) hRho
  filter_upwards [hUV, hPrice j, hSeed i g (ball_subset_ball (min_le_right d e) hg) w w] with
    L hUVL hPriceL hSeeds
  intro a A X₀ R unit birth hb U n
  obtain ⟨_, hLim⟩ := hUVL
  obtain ⟨_, H, hLimit⟩ := hSeeds
  have hLeft : X₀ = X L :=
    nativeUVCalibratedTransferInsertion_limit_unique D g w L (fun m => (hLimit m).1) hLim
  have hRight : (fun m => (A m 0).2.1) = fun m => X L (-m) := by
    funext m
    apply (basis _).ext_elem
    intro v
    exact tendsto_nhds_unique ((hLimit m).2.1 v) (hLim (-m) v)
  have hSecond : (A n j).2.1 =
      sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j (X L) (-n) := by
    rw [nativeReceivingTransferByTransfer_evolution_apply]
    exact (wardAbsorbedMarks_right_eq_nativeReceivingEvolution D g L w w (a n) (a (-n)) j).trans
      (congrArg (sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j) (congrFun hRight n))
  rw [hSecond]
  simp only [U, hLeft]
  exact hPriceL birth hb n

/-- The separate-label terminal scalar on the actual sampled Ward columns. -/
theorem selectedWardSampledTerminal_quarterRate
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧
      ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
        let D := packet7C3SelectedChart P i
        ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
          let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
          let X₀ (n : ℤ × ℤ) := (A n 0).1
          let R := nativeReceivingRemainderByTransfer D g w L
          let unit := nativeSourceUnitAtTransfer D g w L
          ∀ (birth : Option ℕ), birth.getD 0 ≤ j →
            let X := match birth with
              | none => sourceRemainderEvolution R 0 j (X₀ - nativeFiniteDensity D g w L 0 • unit 0)
              | some k => sourceRemainderEvolution R k j (unit k)
            ∀ n, ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j
                (A n j).2.1 (X n, 0))‖ ≤ K * decay (1/4) ^ (j - birth.getD 0) := by
  obtain ⟨d, K, hd, hK, hBound⟩ :=
    selectedWardSampledTerminal_and_orders_quarterRate support hsupport hPrinted P hs hDisc
  refine ⟨d, K, hd, hK, ?_⟩
  intro i w g hg hRho D j
  filter_upwards [hBound i w g hg hRho j] with L hAt
  intro a A X₀ R unit birth hb X n
  exact (hAt birth hb n).1

end TiltedIsing.Impl.Reference.Packet7R1
