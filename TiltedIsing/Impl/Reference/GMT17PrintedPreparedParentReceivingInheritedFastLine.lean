-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartPairingTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartDeterminant
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
import Mathlib.Tactic

/-! # The fast line on the original bare leg of an inherited child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- For an inherited bare endpoint, the finite charge sum of the skew
cell pairing is the printed dressed covariance on the two original
bare legs. The history is the producing shell's prescribed history. -/
theorem printedPreparedBare_skewFastLine_eq (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ))
    (hz : ‖(z : ℂ)‖ < 1) (x y : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector x α * chartConstantSiteVector y β *
      (g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) -
        g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x)))) =
      planeFieldCovariance (dressedLine j z) (bareFieldAt x) (bareFieldAt y) := by
  intro g
  have hguard : ‖KernelChart.z h‖ < 1 := hr ▸ hz
  let L (α β : Fin 4) := g (chartZeroJetSite α (chartSiteCell x))
    (chartZeroJetSite β (chartSiteCell y)) -
    g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x))
  have ht (α β : Fin 4) :
      chartConstantSiteVector x α * chartConstantSiteVector y β * L α β =
        chartConstantSiteVector x α * chartConstantSiteVector y β *
          chartChargeCovariance j (z : ℂ) α β x y := by
    by_cases ha : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
    swap
    · have hv : chartConstantSiteVector x α = 0 := ite_eq_right ha
      simp only [hv, zero_mul]
    by_cases hb : chartSiteParity y = ((β.val % 2 : ℕ) : ℤ)
    swap
    · have hv : chartConstantSiteVector y β = 0 := ite_eq_right hb
      simp only [hv, mul_zero, zero_mul]
    have H := chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hguard α β
      (chartSiteCell x) (chartSiteCell y)
    change L α β = chartChargeCovariance j (KernelChart.z h) α β
      (chartCellSite α (chartSiteCell x)) (chartCellSite β (chartSiteCell y)) at H
    rw [hr, chartCellSite_siteCell ha, chartCellSite_siteCell hb] at H
    rw [H]
  change (∑ α : Fin 4, ∑ β : Fin 4,
    chartConstantSiteVector x α * chartConstantSiteVector y β * L α β) = _
  simp only [ht]
  rw [← chartBareLine_eq_charge]
  simp only [bareFieldAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    planeFieldCovariance_at, smul_eq_mul, dressedLine, Finset.mul_sum, constantSiteVector]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring

/-- The directed entry used in the actual paired contraction of an
inherited bare word, with its own charge mask at each endpoint. -/
theorem printedPreparedBare_directedFastLine_eq (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ))
    (hz : ‖(z : ℂ)‖ < 1) (x y : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector x α * chartConstantSiteVector y β *
      g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y))) =
      if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then
        planeFieldCovariance (dressedLine j z) (bareFieldAt x) (bareFieldAt y) else 0 := by
  intro g
  split_ifs with hxy
  · rw [← printedPreparedBare_skewFastLine_eq D h z hr hz x y]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    by_cases hx : α.val % 2 = 0
    · have hzero : g (chartZeroJetSite β (chartSiteCell y))
          (chartZeroJetSite α (chartSiteCell x)) = 0 :=
        chartPoint_pairing_zero_of_not_black_white D h
          (β, chartSiteCell y) (α, chartSiteCell x)
          (fun hc => (by decide : (0 : ℕ) ≠ 1) (hx.symm.trans hc.2))
      change chartConstantSiteVector x α * chartConstantSiteVector y β *
          g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) =
        chartConstantSiteVector x α * chartConstantSiteVector y β *
          (g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) -
            g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x)))
      rw [hzero, sub_zero]
    · have hv : chartConstantSiteVector x α = 0 := by
        apply ite_eq_right
        rw [hxy.1]
        exact fun he => hx (by exact_mod_cast he.symm)
      simp only [hv, zero_mul]
  · apply Finset.sum_eq_zero
    intro α _
    apply Finset.sum_eq_zero
    intro β _
    by_cases hc : α.val % 2 = 0 ∧ β.val % 2 = 1
    · by_cases hx : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
      · by_cases hy : chartSiteParity y = ((β.val % 2 : ℕ) : ℤ)
        · exact (hxy ⟨by simpa only [hc.1, Nat.cast_zero] using hx,
            by simpa only [hc.2, Nat.cast_one] using hy⟩).elim
        · rw [show chartConstantSiteVector y β = 0 from ite_eq_right hy, mul_zero, zero_mul]
      · rw [show chartConstantSiteVector x α = 0 from ite_eq_right hx, zero_mul, zero_mul]
    · have hzero : g (chartZeroJetSite α (chartSiteCell x))
          (chartZeroJetSite β (chartSiteCell y)) = 0 :=
        chartPoint_pairing_zero_of_not_black_white D h
          (α, chartSiteCell x) (β, chartSiteCell y) hc
      rw [hzero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
