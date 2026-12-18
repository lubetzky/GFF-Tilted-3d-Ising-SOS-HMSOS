-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonTerminal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

/-- Keep the cold activity in the ordinary chart bound used by the
terminal comparison. It is the norm of the literal sampled chart,
estimated by its plane periodization and its ordinary winding error. -/
theorem s8Stopped_comparisonChart_norm_le_of_periodizedError
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (V : JetKernel D.shell.p)
    {κ ρ M Aerr d rate : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hM : 0 ≤ M) (hAerr : 0 ≤ Aerr) (hd : 0 ≤ d)
    (hrate : 0 ≤ rate) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hNorm : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (M * d))
    (hError : ‖Q - G.periodize D hκ hρ j V hV‖ ≤
      Aerr * d * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * infraredScale D.shell j))) :
    ‖Q‖ ≤ (M + Aerr) * d := by
  let Γ := torusFirstStepModePeriodLattice T
  let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
    finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1
  have hPhase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
      ‖phase n a i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun z => by simp [torusFirstStepOrientationCharacter_norm]) (a i.succ).1 γ
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  let P := G.periodize D hκ hρ j V hV
  have hPlane : ‖P‖ ≤ M * d :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hd)).mp
      (((V.periodizedChart_norm_le Γ phase hPhase κ ρ _ hκ hρ hs hV).2).trans hNorm)
  have hExp : Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * infraredScale D.shell j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (Real.sqrt_nonneg _))
  calc
    ‖Q‖ ≤ ‖Q - P‖ + ‖P‖ := by simpa only [sub_add_cancel] using norm_add_le (Q - P) P
    _ ≤ Aerr * d + M * d :=
      add_le_add (hError.trans (mul_le_of_le_one_right (mul_nonneg hAerr hd) hExp)) hPlane
    _ = (M + Aerr) * d := by ring

/-- Choose the finite-size threshold for the terminal error before the
receiving torus. The threshold may depend on the source support. -/
theorem s8Stopped_terminalError_eventually_le {Dterm ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : RGTorusShape, N ≤ T.scale →
      Dterm * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε := by
  have hLimit : Tendsto (fun x : ℝ => Dterm * x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := Dterm)).mul (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hLimit.eventually_le_const hε)
  obtain ⟨N, hN⟩ := exists_nat_ge a
  exact ⟨N, fun T hT => ha (T.scale : ℝ) (hN.trans (Nat.cast_le.mpr hT))⟩

end TiltedIsing.Impl.RG.Packet3

end
