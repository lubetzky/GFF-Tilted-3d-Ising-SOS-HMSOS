-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothWordMass
import Mathlib.Tactic

/-! # Full spatial and degree weights on a smooth outer word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The full dimension-two weighted mass of one balanced smooth UV word,
with a prescribed labelled tuple of source positions. The chart
factorial cancels against the conversion from raw exterior coefficients.
The spatial price on the right sees the sources and the original emitters. -/
theorem physicalT3_uvSmoothOutgoingWord_chartMass_le_of_gridRows
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {J : Finset (RGTorusEdgeOrbit T)} {k n m : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (e : Fin m → Q[T]) (b : ℂ)
    {κ ρ s L : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) (hL : 0 ≤ L) :
    let a := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let m (w : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    let d := physicalT3OuterEmittedDegree h
    let p := physicalT3OuterEmittingLabel h
    let label (i : Fin d) (w : Fin 2) := if (p i).2 = 0 then jetWhiteLabel w else jetBlackLabel w
    let z (i : Fin d) := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T (p i).1)
    let recv (i : Fin d) := physicalT3AssignedSiteReadout G
      (physicalT3UVSmoothOutgoingVector G S O cut r o (p i))
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) →
    (∀ w, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (m w)) ≤ L) →
    let t := 2 * L * firstStepPlanarWeightedNorm a f * ρ * Real.sqrt s
    (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T],
      (ρ * Real.sqrt s)^d / s^2 *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e (fun i => x i + z i)))) *
          ‖b * ∏ i, recv i (label i (w i)) (x i + z i)‖)) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e z))) *
        ‖b‖ * t^d / s^2 := by
  classical
  intro a f m d p label z recv hf hgrid t
  let W x := Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] x))
  let cap := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e z)))
  let price := (ρ * Real.sqrt s)^d / s^2
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hcap : 0 ≤ cap := Real.exp_nonneg _
  have hword := physicalT3_uvSmoothOutgoingWord_weightedMass_le_of_gridRows
    G S O hO cut r hr o ho h (mul_nonneg hκ (Real.sqrt_nonneg s)) hL hf hgrid
  change (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T], ∏ i, W (x i) *
    ‖recv i (label i (w i)) (x i + z i)‖) ≤ _ at hword
  calc
    _ ≤ ∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T],
        (price * (cap * ‖b‖)) * ∏ i, W (x i) * ‖recv i (label i (w i)) (x i + z i)‖ := by
      apply Finset.sum_le_sum
      intro w _
      apply Finset.sum_le_sum
      intro x _
      have hSpatial := physicalT3_uvSourcedDiameterWeight_le_of_receivingDisplacements Γ[T] e z x hκ hs.le
      change _ ≤ cap * ∏ i, W (x i) at hSpatial
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpatial (norm_nonneg _)) hprice).trans_eq ?_
      rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
      ring
    _ ≤ (price * (cap * ‖b‖)) * (2 * L * firstStepPlanarWeightedNorm a f)^d := by
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hword (mul_nonneg hprice (mul_nonneg hcap (norm_nonneg _)))
    _ = _ := by
      dsimp only [price, t]
      simp only [mul_pow]
      ring

end TiltedIsing.Impl.RG.Packet3
