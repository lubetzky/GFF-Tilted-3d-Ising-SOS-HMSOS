-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
import Mathlib.Tactic

/-! # Extra spatial weight on the actual planar UV history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The bare smooth history keeps an additional length weight after
paying its source-to-emitter diameter. Only the selected fast lines
are reweighted inside the Wick mass. -/
theorem physicalFieldBarePlanarSmoothChart_lengthMass_le_of_receiving
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {r m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) {κ ρ s L τ δ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hδ : 0 < δ) :
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ L) →
    let marks := vacuumLiftedSourceEdge T e u.val.2
    let src (j : Fin (m+1)) : Pt ⧸ Γ[T] := torusFirstStepModeCoordinates (marks j).1
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
      (sourceAllocatedDirections owner marks i)
    let c := κ * Real.sqrt 2 + τ
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let selected x := (firstIntegrationSpatialWeight (c * Real.sqrt s) x : ℂ) * fast x
    let chart := physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs
    ENNReal.ofReal (Real.exp (τ * Real.sqrt (s * h.length))) * ENNReal.ofReal (s^2 * ‖chart‖) ≤
      ((m+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∏ i, ‖amp i‖) *
        ((∏ i, ENNReal.ofReal (Real.exp (c^2 * s / (2*δ)) *
          Real.exp (δ * ((u.val.1 i).edges.card : ℝ)))) *
          h.mass fast selected (2 * L * ρ * Real.sqrt s)) := by
  intro g hg marks src amp c fast selected chart
  let E a := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.length)))
  let pref := ((m+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (∏ i, ‖amp i‖)
  let t := 2 * L * ρ * Real.sqrt s
  let reserve := ∏ i, ENNReal.ofReal (Real.exp (c^2 * s / (2*δ)) *
    Real.exp (δ * ((u.val.1 i).edges.card : ℝ)))
  have hmass := physicalFieldBarePlanarSmoothChart_mass_le_of_receiving D β ξ w G S O hO
    e owner u h hn hκ hρ hs hL hg
  have hrad : κ * Real.sqrt (s * (2 * h.length)) = (κ * Real.sqrt 2) * Real.sqrt (s * h.length) := by
    rw [show s * (2 * h.length) = 2 * (s * h.length) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  change ENNReal.ofReal (s^2 * ‖chart‖) ≤
    pref * (ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * (2 * h.length)))) * h.mass fast fast t) at hmass
  rw [hrad] at hmass
  have hE : E τ * E (κ * Real.sqrt 2) = E c := by
    unfold E c
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) hτ
  have hlength : E c * h.mass fast fast t ≤ reserve * h.mass fast selected t :=
    h.lengthWeight_mul_mass_le_of_sizeReserve fast hs.le le_rfl hc hδ
  change E τ * ENNReal.ofReal (s^2 * ‖chart‖) ≤ pref * (reserve * h.mass fast selected t)
  calc
    _ ≤ E τ * (pref * (E (κ * Real.sqrt 2) * h.mass fast fast t)) :=
      mul_le_mul_of_nonneg_left hmass bot_le
    _ = pref * (E c * h.mass fast fast t) := by rw [← hE]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hlength bot_le

end TiltedIsing.Impl.RG.Packet3
