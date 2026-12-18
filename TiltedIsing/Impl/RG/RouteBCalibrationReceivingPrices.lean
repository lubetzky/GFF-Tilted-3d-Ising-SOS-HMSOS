-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagPreselectionUnitDegree

/-! # Canonical receiving prices for the projected physical calibration -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion
open TiltedIsing.Impl.Reference

/-- The preselection certificate chooses the receiving degree and the
recurrence predecessor degree together. Its wide receiving degree is
exactly twice the latter, so the unit-degree reserve from the promoted
chooser supplies the physical admission guard. -/
theorem packet9RouteB_calibrationReceivingPrices_of_unitDegree
    (sp u q i g : P188.Pos) {ρMax : ℝ}
    (hDegree : packet8ShortLagPreselectionUnitDegree sp u q i g ≤ ρMax) :
    let p := packet8RouteBItem5PricesAt sp u q i g
      ∃ k κ τ b δ₀ B₀ CU : ℝ,
        0 < k ∧ k ≤ p.2.2.val ∧
        packet8ShortLagPreselectionUnitDegree sp u q i g = 2 * b ∧ 2 * b ≤ ρMax ∧
        1 ≤ b ∧ 1 ≤ B₀ ∧ 0 ≤ CU ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        0 < κ ∧ κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose ∧
        0 ≤ τ ∧
        4 * (Real.sqrt p.2.1.val / b) ≤ 9 / 100 ∧ 8 * Real.sqrt p.2.1.val ≤ b / 2 ∧
        (∀ AD : AdaptedInfraredCutoffData,
          let D := physicalKernelChart AD false
          (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ 16 * sp.val →
          κ + 12 * τ ≤ k ∧ (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ k ∧
          Packet8RouteBItem5CostAt D p.1.val p.2.1.val p.2.2.val 1 1 1 1 k (2 * b) δ₀ ∧
          Item5FiniteUnitBound D k 1 1 1 1 p.1.val p.2.1.val 1 κ τ b (2 * b) δ₀ CU ∧
          ∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
            Item5CommonPredecessorBounds D k 1 1 1 1 p.1.val p.2.1.val 1 κ τ b δ₀ B₀ m E ET S ST) := by
  intro p
  obtain ⟨k, κ, τ, b, δ₀, B₀, CU, hEq, hδ₀, hδ₁, hb, hB₀, hCU, hκ, hRate,
    hτ, hWide, hLine, hGram, hVac, hCert⟩ := packet8ShortLagPreselectionUnitDegree_spec sp u q i g
  have hk : 0 < k := hκ.trans_le ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hτ)).trans hWide)
  let k₀ := min k (packet8RouteBItem5PricesAt sp u q i g).2.2.val
  have hk₀ : 0 < k₀ := lt_min hk (packet8RouteBItem5PricesAt sp u q i g).2.2.property
  have hkPrice : k₀ ≤ (packet8RouteBItem5PricesAt sp u q i g).2.2.val := min_le_right ..
  have hCap : 2 * b ≤ ρMax := hEq ▸ hDegree
  refine ⟨k₀, κ, τ, b, δ₀, B₀, CU, hk₀, hkPrice, hEq, hCap, hb, hB₀, hCU, hδ₀, hδ₁,
    hκ, hRate, hτ, hGram, hVac, ?_⟩
  intro AD D hJet
  have hc := hCert AD hJet
  have hkEq : k₀ = k := min_eq_left hc.1.2.1
  rw [hkEq]
  refine ⟨hWide, hLine, ?_⟩
  rw [← hEq]
  exact hc

end TiltedIsing.Impl.RG.Weak51
end
