-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinary

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer
open scoped ENNReal

/-- Changing the norm rate on a summable periodized ordinary input keeps
the same decoded coefficients. This lets the sourced prefix choose its
width after the ordinary error preflight. -/
theorem s8Stopped_periodize_decode_eq_of_two_rates
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (V : JetKernel D.shell.p)
    {κ κ' ρ : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hρ : 0 < ρ)
    (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (hV' : V.FiniteAt κ' ρ (infraredScale D.shell j)) :
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell j
    finiteVolumeJetChartDecode Γ κ ρ s (G.periodize D hκ hρ j V hV) =
      finiteVolumeJetChartDecode Γ κ' ρ s (G.periodize D hκ' hρ j V hV') := by
  intro Γ s
  let phase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
    finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1
  have hPhase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) : ‖phase n a i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun z => by simp [torusFirstStepOrientationCharacter_norm]) (a i.succ).1 γ
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hn := V.periodizedChart_norm_le Γ phase hPhase κ ρ s hκ hρ hs hV
  have hw := V.periodizedChart_norm_le Γ phase hPhase κ' ρ s hκ' hρ hs hV'
  exact hn.1.trans hw.1.symm

end TiltedIsing.Impl.RG.Packet3
