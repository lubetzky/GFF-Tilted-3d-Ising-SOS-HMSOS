-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRowMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSpan
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleOutgoingReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedOneStep

/-! # Conversion to the original packed planar fast mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The actual smooth planar chart is bounded by the unmarked fast
history with the receiving degree radius, both original factorials,
and one spatial charge on the tree joining source and emitted sites. -/
theorem physicalFieldBarePlanarSmoothChart_mass_le_of_receiving
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {r m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) {κ ρ s L : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hL : 0 ≤ L) :
    let a := κ * Real.sqrt s
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ L) →
    let marks := vacuumLiftedSourceEdge T e u.val.2
    let src (j : Fin (m+1)) : Q[T] := torusFirstStepModeCoordinates (marks j).1
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
      (sourceAllocatedDirections owner marks i)
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let chart := physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs
    ENNReal.ofReal (s^2 * ‖chart‖) ≤
      ((m+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∏ i, ‖amp i‖) *
        (ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * (2 * h.length)))) *
          h.mass fast fast (2 * L * ρ * Real.sqrt s)) := by
  intro a g hg marks src amp fast chart
  let z (i : Fin (n+2)) : Q[T] := h.emitterSite (Fin.cast hn i)
  let t := 2 * L * ρ * Real.sqrt s
  let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
  have ht : 0 ≤ t := by unfold t; positivity
  have hspan := physicalFieldBarePlanar_sourceEmitterDiameter_le e owner u h
  let z₀ (i : Fin h.degree) : Q[T] := h.emitterSite i
  let equiv := Equiv.sumCongr (Equiv.refl (Fin (m+1))) (finCongr hn)
  have hmatch : (Sum.elim src z₀) ∘ equiv = Sum.elim src z := by
    funext i
    cases i <;> rfl
  have hdiam : quotientTupleDiameter Γ[T] (Sum.elim src z) ≤ 2 * h.length := by
    rw [← hmatch, quotientTupleDiameter_eq_diam, equiv.surjective.range_comp]
    rw [← quotientTupleDiameter_eq_diam]
    refine le_trans (le_of_eq ?_) hspan
    congr 1
    funext i
    cases i <;> rfl
  have hnorm := physicalFieldBarePlanarSmoothChart_norm_le_of_receivingMass D β ξ w G S O hO
    e owner u h hn src hκ hρ hs hL hg
  change ‖chart‖ ≤ Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src z))) *
    ‖b‖ * t^(n+2) / s^2 at hnorm
  have hnorm' : s^2 * ‖chart‖ ≤ Real.exp (κ * Real.sqrt (s * (2 * h.length))) * ‖b‖ * t^h.degree := by
    rw [mul_comm (s^2), ← le_div_iff₀ (pow_pos hs _), ← hn]
    refine hnorm.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg s))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (pow_nonneg ht _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs.le)) hκ)
  refine (ENNReal.ofReal_le_ofReal hnorm').trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_norm,
    physicalFieldBarePlanarBBFFactor_enorm D β ξ w G S O e owner u h]
  have hr := h.mass_mul_radius fast fast (t := 1) zero_le_one ht
  rw [one_mul, ← ENNReal.ofReal_pow ht] at hr
  rw [hr]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
