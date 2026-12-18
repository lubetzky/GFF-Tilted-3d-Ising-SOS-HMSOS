-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagOrdinaryAdmission
public import TiltedIsing.Impl.RG.DensityShortLagLinearAdmissibility
public import TiltedIsing.Impl.RG.DensityShortLagStoppedEndpointBudget
import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPricesOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

/-- The counted endpoint and causal history give source-free admission of
both runs at the prescribed Item 5 prices once their shell controls hold. -/
theorem packet8_shortLagPhysicalAndLinearUnitAdmission_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C : JetFlowConstants} (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {κ b c₁ cΓ δ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hRate : 12 * κ ≤ C.κ / 8)
    (hDegree : b ≤ C.ρ) (hδ : 0 < δ)
    (hShell : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let Y := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (Y.oldPair j) κ (2 * c₁) (2 * cΓ) 1 ∧
        SourceRGShellBounds T.native j κ c₁ cΓ
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) :
    Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      ∀ j, (packet8NativeRunYPhysical T).withoutSources.Admissible
        κ b 1 1 1 1 (2 * c₁) (2 * cΓ) 1 δ 0 j ∧
        (packet8NativeRunYLinearPairing T).withoutSources.Admissible
          κ b 1 1 1 1 (2 * c₁) (2 * cΓ) 1 δ 0 j := by
  obtain ⟨Q, hQ, hEnd⟩ :=
    packet8_shortLagOrdinaryEndpointBudget_on_stoppedSelection P hEnvelope hCaps hκ hb hRate hDegree
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hCold := (firstBulkRate_tendsto_zero B q hq).eventually_le_const (div_pos hδ hQ)
  obtain ⟨βcold, hColdAt⟩ := eventually_atTop.mp (hScale.and hCold)
  filter_upwards [hEnd, packet8RouteBPhysical_historyPricesOn_of_causalCaps P hCaps hδ one_pos,
    hShell, eventually_ge_atTop βcold] with β₀ hEnd hHistory hShell hβ₀
  intro hbase β hβ hbβ x y hx
  obtain ⟨hScaleAt, hLimit⟩ := hColdAt β (hβ₀.trans ((le_max_right ..).trans hβ))
  have hPrice : Q * P.nativeScale β ⟨(x,y), hx⟩ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hQ).mp ((hScaleAt ⟨(x,y), hx⟩).trans hLimit)
  obtain ⟨hT, hShells⟩ := hShell hbase β hβ hbβ x y hx
  have hHist := hHistory hbase β hβ hbβ x y hx
  have hOrd := ((hEnd hbase β hβ hbβ x y hx).2 0).2.1 (Set.mem_univ none)
  intro T j
  have hY := Item5PrescribedExpansion.withoutSources_admissible_of_ordinary_table
    (packet8NativeRunYPhysical T)
    (J := j) (ρ := 1) (Cend := 1) zero_le_one (packet8NativeRunYPhysical_initialRatio _)
    (hOrd.trans (ENNReal.ofReal_le_ofReal hPrice))
    (fun t _ => ⟨(hHist t).1, (hHist t).2.1, (hHist t).2.2, (hShells t).1⟩)
  exact ⟨hY, packet8NativeRunYLinearPairing_admissible_of_shellBounds _ hT hY
    (fun t _ => (hShells t).2)⟩

end TiltedIsing.Impl.RG.Weak51
