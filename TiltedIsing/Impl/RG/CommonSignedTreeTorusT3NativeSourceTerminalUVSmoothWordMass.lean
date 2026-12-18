-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVOutgoingLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingNativeWord
import Mathlib.Tactic

/-! # Weighted outgoing mass at a full balanced UV history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The complete surviving word spends the same outgoing and receiving
prices at every slot. The lifted black and white field-unit factors
cancel on the original balanced history. -/
theorem physicalT3_uvSmoothOutgoingWord_weightedMass_le_of_gridRows
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) :
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let m (w : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    let d := physicalT3OuterEmittedDegree h
    let p := physicalT3OuterEmittingLabel h
    let label (i : Fin d) (w : Fin 2) := if (p i).2 = 0 then jetWhiteLabel w else jetBlackLabel w
    let z (i : Fin d) := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T (p i).1)
    let recv (i : Fin d) (w : Fin 2) (x : Q[T]) :=
      physicalT3AssignedSiteReadout G (physicalT3UVSmoothOutgoingVector G S O cut r o (p i))
        (label i w) (x + z i)
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) →
    (∀ w, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (m w)) ≤ L) →
    (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T], ∏ i,
      Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] (x i))) * ‖recv i (w i) (x i)‖) ≤
      (2 * L * firstStepPlanarWeightedNorm a f) ^ d := by
  classical
  intro f m d p label z recv hf hgrid
  let M := firstStepPlanarWeightedNorm a f
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let balance (c : Fin 2) :=
    ‖physicalT3OuterOutgoingSiteUnit T G.twist rB rW (decide (c = 0))‖ *
      (if c = 0 then |rB| else |rW|)
  let W (x : Q[T]) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] x))
  let row i w := firstStepTorusWeightedNorm Γ[T] a (recv i w)
  have hrow (i : Fin d) (w : Fin 2) : row i w ≤ L * (balance (p i).2 * M) := by
    exact (physicalT3_uvSmoothOutgoingVector_weightedMass_le G S O hO cut r o (p i) w ha).trans
      (mul_le_mul (hgrid w) (physicalT3_outerSiteLine_weightedMass_le_of_planar G cut r o ho (p i) ha hf)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hL)
  have hpair : balance 0 * balance 1 = 1 := by
    have hd := Real.sqrt_pos.mpr cut.cutoff.d.property
    exact physicalT3_outerOutgoing_colourPair_norm T G.twist (div_ne_zero hr hd.ne') (mul_ne_zero hr hd.ne')
  have hbal : (Finset.univ.filter fun i => (p i).2 = 0).card =
      (Finset.univ.filter fun i => (p i).2 ≠ 0).card := physicalT3_outerEmittedColour_balanced h
  have hprod : (∏ i : Fin d, balance (p i).2) = 1 := by
    have hcase (c : Fin 2) : balance c = if c = 0 then balance 0 else balance 1 := by
      fin_cases c <;> rfl
    rw [show (fun i : Fin d => balance (p i).2) = _ from funext (fun i => hcase (p i).2)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hbal, ← mul_pow, hpair, one_pow]
  calc
    _ = ∏ i : Fin d, ∑ w : Fin 2, row i w := by
      simp only [row, firstStepTorusWeightedNorm]
      change (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T], ∏ i, W (x i) * ‖recv i (w i) (x i)‖) = _
      rw [Fintype.prod_sum]
      simp_rw [Fintype.prod_sum]
      rfl
    _ ≤ ∏ i : Fin d, (2 * L * M) * balance (p i).2 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg fun w _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      · intro i _
        calc
          _ ≤ ∑ _w : Fin 2, L * (balance (p i).2 * M) := Finset.sum_le_sum fun w _ => hrow i w
          _ = _ := by simp only [Fin.sum_univ_two]; ring
    _ = _ := by rw [Finset.prod_mul_distrib, hprod, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end TiltedIsing.Impl.RG.Packet3
