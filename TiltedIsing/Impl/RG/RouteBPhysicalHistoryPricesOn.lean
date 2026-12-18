-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPrices
public import TiltedIsing.Impl.RG.AtomicCovarianceOn

import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Physical history bounds on the stopped Route B trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter FiniteWindow.TwoRun
open scoped Topology

/-- Once the Item 5 activity threshold and scalar price have been fixed,
the literal stopped trace meets both history bounds for all shells. -/
theorem packet8RouteBPhysical_historyPricesOn_of_causalCaps
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {δ Cz : ℝ} (hδ : 0 < δ) (hCz : 0 < Cz) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      let Y := packet8NativeRunYPhysical A.trajectory
      ∀ j, ‖(Y.history j).1‖ ≤ δ ∧
        ‖(Y.history j).2‖ ≤ Cz * δ ^ 2 ∧ ‖Y.outgoing j‖ ≤ Cz * δ ^ 2) := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βcaps, hAt⟩ := along_stopped P.hRun hAlong
  obtain ⟨B₀, q, hq, hScale⟩ := P.nativeScale_decay
  let r := min 1 (min (δ / (2 * B)) (Cz * δ ^ 2 / B))
  have hr : 0 < r := lt_min zero_lt_one
    (lt_min (div_pos hδ (by positivity)) (by positivity))
  have hCold := (firstBulkRate_tendsto_zero B₀ q hq).eventually_lt_const hr
  obtain ⟨βcold, hColdAt⟩ := eventually_atTop.mp (hScale.and hCold)
  filter_upwards [eventually_ge_atTop (max βcaps βcold)] with β₀ hβ₀
  intro hbase β hβ hb x y hx
  obtain ⟨hT, hFlow⟩ := hAt β₀ ((le_max_left ..).trans hβ₀) β hβ hb x y hx
  let d := P.nativeScale β ⟨(x, y), hx⟩
  have hβcold : βcold ≤ β :=
    ((le_max_right ..).trans hβ₀).trans ((le_max_right ..).trans hβ)
  obtain ⟨hUpper, hLimit⟩ := hColdAt β hβcold
  have hd : d ≤ r := (hUpper ⟨(x, y), hx⟩).trans hLimit.le
  have hd₀ : 0 ≤ d := by
    obtain ⟨⟨_, _, O, _, _, _, hO, _, _⟩, _⟩ := hFlow
    exact O.dBeta_pos.le.trans hO
  have hd₁ : d ≤ 1 := hd.trans (min_le_left ..)
  have hSq : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr hd₁)]
  have hOrd : 2 * B * d ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * B)).mp
      (hd.trans ((min_le_right ..).trans (min_le_left ..)))
  have hRat : B * d ^ 2 ≤ Cz * δ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hSq hB.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (hd.trans ((min_le_right ..).trans (min_le_right ..)))
  dsimp only
  intro j
  obtain ⟨h₁, h₂, h₃⟩ := p8YPhysical_historyPrices_of_causalCaps _ hT C hB.le hFlow j
  exact ⟨h₁.trans hOrd, h₂.trans hRat, h₃.trans hRat⟩

end TiltedIsing.Impl.RG.Weak51
