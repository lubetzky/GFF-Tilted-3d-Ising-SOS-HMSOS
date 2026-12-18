-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesReadout

/-! # The scale-halving carry after summing the retained orders -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Read the convergent chart series after the receiving-scale carry.
The localization is subtracted with its entering coefficients. -/
theorem sourcedJetChartPolynomial_tsum_sub_halfCarry
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d : ℕ}
    (pos : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (cap : ℕ) (ψ : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace d)
    (orders : ℕ → SourcedJetChart Γ) (hOrders : Summable orders)
    (localization : SourcedJetChart Γ) :
    let read := sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap ψ
    read ((∑' r, orders r) - sourcedJetHalfCarry Γ pos 2 κ ρ s hκ hρ hs localization) =
      (∑' r, read (orders r)) -
        sourcedJetChartPolynomial Γ pos κ ρ s cap ψ localization := by
  intro read
  rw [map_sub]
  change
    sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap ψ (∑' r, orders r) -
      sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap ψ
        (sourcedJetHalfCarry Γ pos 2 κ ρ s hκ hρ hs localization) = _
  rw [sourcedJetChartPolynomial_halfCarry, sourcedJetChartPolynomial_tsum Γ pos κ ρ
    (s / 2) cap ψ orders hOrders]

end TiltedIsing.Impl.RG
