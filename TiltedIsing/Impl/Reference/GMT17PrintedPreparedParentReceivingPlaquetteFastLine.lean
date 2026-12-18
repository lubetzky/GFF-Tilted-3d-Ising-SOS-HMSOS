-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import TiltedIsing.Impl.Reference.GMT17NativeChartPairingTransport
import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
import Mathlib.Tactic

/-! # A selected fast pair of the shell-one bare plaquette -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- On the original physical sites of a bare word, the signed
black/white sum of the actual chart top pairing is the single printed
native line. The proof keeps the two restored site coefficients on
the selected occurrences, including their parity and Fermi phases. -/
theorem printedPreparedBare_topFastLine_eq (D : InfraredShellData)
    (x y : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let L (α β : Fin 4) :=
      g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) -
        g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x))
    (∑ α : Fin 4, ∑ β : Fin 4,
      chartConstantSiteVector x α * chartConstantSiteVector y β * L α β) =
      planeTopPhysicalLine (x - y) := by
  intro g L
  let h : Hist 0 := fun _ => (0, 0)
  have hz : ‖KernelChart.z h‖ < 1 := by change ‖(0 : ℂ)‖ < 1; norm_num
  have hpair (α β : Fin 4) :
      chartConstantSiteVector x α * chartConstantSiteVector y β * L α β =
        chartConstantSiteVector x α * chartConstantSiteVector y β *
          chartChargeCovariance 0 0 α β x y := by
    by_cases ha : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
    swap
    · have hv : chartConstantSiteVector x α = 0 := ite_eq_right ha
      simp only [hv, zero_mul]
    by_cases hb : chartSiteParity y = ((β.val % 2 : ℕ) : ℤ)
    swap
    · have hv : chartConstantSiteVector y β = 0 := ite_eq_right hb
      simp only [hv, mul_zero, zero_mul]
    have H := chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hz α β
      (chartSiteCell x) (chartSiteCell y)
    change L α β = chartChargeCovariance 0 0 α β
      (chartCellSite α (chartSiteCell x)) (chartCellSite β (chartSiteCell y)) at H
    rw [chartCellSite_siteCell ha, chartCellSite_siteCell hb] at H
    rw [H]
  simp only [hpair]
  rw [← chartBareLine_eq_charge]
  have hcov := covariance_bareFieldAt x y
  simp only [bareFieldAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    planeFieldCovariance_at, smul_eq_mul, dressedLine, Complex.ofReal_zero] at hcov
  rw [← hcov]
  simp only [Finset.mul_sum, constantSiteVector, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
