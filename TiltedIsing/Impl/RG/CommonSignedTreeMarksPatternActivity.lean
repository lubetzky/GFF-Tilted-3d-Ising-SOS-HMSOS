-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCompensatedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksMonomialActivity
import Mathlib.Tactic

/-! # The pattern activity for the rooted tree series -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3
open scoped BigOperators ENNReal NNReal

/-- One complete placed field word with its source multiplicities. -/
abbrev CorrectionPattern := Σ n : ℕ, (Fin n → JetLeg × Pt) × FirstBulkSourceMultiIndex

/-- The physical field locations together with the two endpoints of
each edge in the source support. -/
@[expose] noncomputable def correctionPatternSupport (p : CorrectionPattern) :
    Finset FieldOccurrence :=
  firstBulkSourceMarkedSupport (Finset.univ.image fun j => (correctionSite (p.2.1 j)).1) p.2.2

/-- Absolute child activity with the complete field factorial. Source
multiplicities come from regrouping the ordered-word allocation. -/
@[expose] noncomputable def correctionPatternActivity
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (ρ : ℝ≥0)
    (p : CorrectionPattern) : ℝ≥0∞ :=
  ENNReal.ofReal (‖correctionChildCoefficient T p.2.2 p.1 p.2.1‖ *
    (c.val^p.1 / p.1.factorial) * (ρ : ℝ)^firstBulkSourceDegree p.2.2 *
    Real.exp (a.val * anchoredTreeLength (correctionPatternSupport p)))

/-- The pattern activity at any physical root is bounded by the sum of
the compensated empty-word activity and the positive seed activity. -/
theorem correctionPattern_rootedActivity_le_of_reserve
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) {u : ℝ} (hu : 0 ≤ u)
    (ha : a.val ≤ T.spatialWeight.val) (hc : 2 * c.val * Real.exp u ≤ T.fieldWeight.val)
    {ρ ρWide R : ℝ≥0} (hR : 0 < R) (hρR : ρWide ≤ R)
    (hρ : (ρ : ℝ) * Real.exp (2*u) ≤ ρWide) (root : FieldOccurrence) :
    (∑' p : CorrectionPattern, if root ∈ correctionPatternSupport p then
        correctionPatternActivity T a c ρ p *
          rootedTreeExpWeight (ENNReal.ofReal u) (correctionPatternSupport p) else 0) ≤
      (ENNReal.ofReal d + ENNReal.ofReal (((∑ n ∈ Finset.range 5,
        ((Fintype.card JetLeg : ℝ) * c.val)^n) * Real.exp (4 * (a.val + u)) *
        (2 * T.outer.shell.dStar.val + 4)) * ‖T.parameter.val‖)) +
      ENNReal.ofReal ((ρWide : ℝ) / R) *
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R := by
  classical
  let row (n : ℕ) (μ : FirstBulkSourceMultiIndex) (z : Fin n → JetLeg × Pt) :=
    let p : CorrectionPattern := ⟨n, z, μ⟩
    if root ∈ correctionPatternSupport p then correctionPatternActivity T a c ρ p *
      rootedTreeExpWeight (ENNReal.ofReal u) (correctionPatternSupport p) else 0
  let base (n : ℕ) (μ : FirstBulkSourceMultiIndex) (z : Fin n → JetLeg × Pt) :=
    if μ = 0 then row n μ z else 0
  let pos (n : ℕ) (μ : FirstBulkSourceMultiIndex) (z : Fin n → JetLeg × Pt) :=
    if μ = 0 then 0 else row n μ z
  have hsplit (n : ℕ) (μ : FirstBulkSourceMultiIndex) (z : Fin n → JetLeg × Pt) :
      row n μ z = base n μ z + pos n μ z := by
    by_cases h : μ = 0 <;> simp [base, pos, h]
  have hbase (n : ℕ) : (∑' μ, ∑' z, base n μ z) = ∑' z, row n 0 z := by
    rw [tsum_eq_single 0 (fun μ hμ => by simp [base, hμ])]
    simp [base]
  have hbSplit (n : ℕ) :
      (∑' z, row n 0 z) = ∑' (l : Fin n → JetLeg) (x : Fin n → Pt), row n 0 (fun j => (l j, x j)) := by
    exact ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => Pt)).tsum_eq
      (fun z => row n 0 (fun j => (z.1 j, z.2 j)))).trans
        (ENNReal.tsum_prod' (f := fun z : (Fin n → JetLeg) × (Fin n → Pt) =>
          row n 0 (fun j => (z.1 j, z.2 j))))
  calc
    _ = ∑' n, ∑' μ, ∑' z, row n μ z := by
      change (∑' p : CorrectionPattern, row p.1 p.2.2 p.2.1) = _
      refine (ENNReal.tsum_sigma' (fun p : CorrectionPattern => row p.1 p.2.2 p.2.1)).trans ?_
      apply tsum_congr
      intro n
      exact (ENNReal.tsum_prod' (f := fun z : (Fin n → JetLeg × Pt) × FirstBulkSourceMultiIndex =>
        row n z.2 z.1)).trans ENNReal.tsum_comm
    _ = (∑' n, ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt, row n 0 (fun j => (l j, x j))) +
        ∑' n, ∑' μ, ∑' z, pos n μ z := by
      have h (n : ℕ) : (∑' μ, ∑' z, row n μ z) =
          (∑' μ, ∑' z, base n μ z) + ∑' μ, ∑' z, pos n μ z := by
        simp_rw [hsplit, ENNReal.tsum_add]
      simp_rw [h, ENNReal.tsum_add, hbase, hbSplit]
    _ ≤ _ := by
      apply add_le_add
      · simpa only [row, correctionPatternSupport, correctionPatternActivity,
          correctionChildCoefficient, ite_true, firstBulkSourceDegree_zero,
          firstBulkSourceMarkedSupport_zero, pow_zero, mul_one] using
            rootedOuterInputMass_le_of_reserve T a c ha hu hc root
      · refine le_trans ?_ (rootedMonomialActivity_le_of_markedNorm T a c hu ha hc hR hρR hρ root)
        refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun μ =>
          ENNReal.tsum_le_tsum fun z => ?_
        by_cases hμ : μ = 0 <;>
          simp [pos, row, hμ, correctionPatternActivity, correctionPatternSupport] <;> rfl

end TiltedIsing.Impl.RG.P188
