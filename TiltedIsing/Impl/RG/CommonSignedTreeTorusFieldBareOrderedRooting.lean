-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCount
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOmittedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import Mathlib.Tactic

/-! # Root an arbitrary assigned mass over the whole planar image fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The bare planar histories of a fixed word and allocation reduce to
an endpoint-rooted tree sum. The source incidence reserve spends the
local degree factorials against the original source factorial. -/
theorem fieldTreeSplit_planarAllocated_mass_le_of_tupleBounds
    (T : RGTorusShape) {m k : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin (k+1))
    {ι : (p : Fin (k+1) → TorusFirstTreesPlanarInput) → Type*}
    (mass : (u : VacuumPlanarTuple T e owner) → ι u.val.1 → ℝ≥0∞) (Z : ℝ≥0∞)
    (activity : TorusFirstTreesPlanarInput → ℝ≥0∞) (line : HexVertex → HexVertex → ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ)
    (hrow : ∀ u : VacuumPlanarTuple T e owner,
      (∑' h, mass u h) ≤
        Z * (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line u.val.1 /
          ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞))) :
    let reserved p := ENNReal.ofReal (Real.exp (δ * p.edges.card)) * activity p
    let root := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
      (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support reserved line p /
        ((k+1).factorial : ℝ≥0∞)) *
        (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0)
    (∑' u : VacuumPlanarTuple T e owner, ∑' h, mass u h) ≤
      Z * (root * ENNReal.ofReal (δ⁻¹ ^ m * sourceAllocationFactor owner)) := by
  intro reserved root
  let F (p : TorusFirstTreesPlanarInput) := Real.exp (δ * p.edges.card)
  let t (p : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line p / ((k+1).factorial : ℝ≥0∞)
  let r (p : Fin (k+1) → TorusFirstTreesPlanarInput) : ℝ≥0∞ :=
    if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0
  let M := ENNReal.ofReal (δ⁻¹ ^ m * sourceAllocationFactor owner)
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (vacuumFirstChange_planarAllocated_root_le T e owner
      (fun p => t p / ((m+1).factorial : ℝ≥0∞))).trans ?_
  change (∑' p, (t p / ((m+1).factorial : ℝ≥0∞)) * r p *
    ∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) ≤ root * M
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  have h := vacuumTreeSplit_sourceImageChoices_le_of_sizeReserve owner
    (fun v => (p v).edges.card) hδ
  have hF : (∏ v, ENNReal.ofReal (F (p v))) = ENNReal.ofReal (∏ v, F (p v)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
  have hchoose :
      (∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) / ((m+1).factorial : ℝ≥0∞) ≤
        (∏ v, ENNReal.ofReal (F (p v))) * M := by
    rw [hF, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
    have hfac : (0 : ℝ) < ((m+1).factorial : ℝ) := by positivity
    have hnum : ENNReal.ofReal (∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ)) =
        ∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞) := by
      simp only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← hnum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hfac]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using h)
  have hweight : firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support reserved line p /
      ((k+1).factorial : ℝ≥0∞) =
      (∏ v, ENNReal.ofReal (F (p v))) * t p := by
    unfold t
    rw [vacuumFirstChange_tupleWeight_mul_endpointFactors, mul_div_assoc]
  calc
    _ = t p * r p * ((∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) /
        ((m+1).factorial : ℝ≥0∞)) := by simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ t p * r p * ((∏ v, ENNReal.ofReal (F (p v))) * M) :=
      mul_le_mul_of_nonneg_left hchoose bot_le
    _ = _ := by rw [hweight]; dsimp only [r]; ac_rfl

end TiltedIsing.Impl.RG.Packet3

