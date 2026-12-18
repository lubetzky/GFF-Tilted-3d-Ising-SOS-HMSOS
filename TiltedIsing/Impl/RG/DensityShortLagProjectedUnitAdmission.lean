-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagStoppedUnitAdmission
import TiltedIsing.Impl.RG.RouteBProjectedShellPrices
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import Mathlib.Tactic

/-! # Physical and linear admission from projected shell prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference.Packet7R1

/-- The retained causal caps supply the physical shell at the shared
admission prices. The linear replacement uses its own shell control. -/
theorem packet8_shortLagPhysicalAndLinearUnitAdmission_of_causalShells
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C : JetFlowConstants} (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {B M K cPlanar Cp : ℝ}
    (hFlow : P188.Along P.hRun.selection
      (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    {κ b c₁ cΓ δ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hRate : 12 * κ ≤ C.κ / 8)
    (hDegree : b ≤ C.ρ) (hδ : 0 < δ) (h₁ : C.c₁ ≤ c₁) (hΓ : C.cΓ ≤ cΓ)
    (hLinear : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      ∀ j, SourceRGShellBounds T.native j κ c₁ cΓ
        (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) :
    Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      ∀ j, (packet8NativeRunYPhysical T).withoutSources.Admissible
        κ b 1 1 1 1 (2 * c₁) (2 * cΓ) 1 δ 0 j ∧
        (packet8NativeRunYLinearPairing T).withoutSources.Admissible
          κ b 1 1 1 1 (2 * c₁) (2 * cΓ) 1 δ 0 j := by
  apply packet8_shortLagPhysicalAndLinearUnitAdmission_on_stoppedSelection
    P hEnvelope hCaps hκ hb hRate hDegree hδ
  obtain ⟨βflow, hAt⟩ := along_stopped P.hRun hFlow
  have hκC : κ ≤ C.κ := by linarith only [hκ, hRate]
  filter_upwards [eventually_ge_atTop βflow, hLinear] with β₀ hβflow hLinearAt
  intro hbase β hβ hbβ x y hx
  obtain ⟨hT, hCausal⟩ := hAt β₀ hβflow β hβ hbβ x y hx
  refine ⟨hT, fun j => ⟨?_, hLinearAt hbase β hβ hbβ x y hx j⟩⟩
  exact packet8RouteBProjected_shellPrices_of_causalCaps _ hT C hCausal hκ hκC
    (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    (mul_le_mul_of_nonneg_left hΓ zero_le_two) 1 j

end TiltedIsing.Impl.RG.Weak51
