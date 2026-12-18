-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleFubini
import Mathlib.Tactic

/-! # Size-reserved omission in the complete bare planar field series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped BigOperators

/-- The first large primitive pays for omission on the original planar tuple.
The estimate uses the same product of size weights as the shell-zero
rooted field series. -/
private theorem planarFieldOmission_weight_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} {e : Fin (m+1) → CoefficientRgEdge}
    {owner : Fin (m+1) → Fin k} (u : VacuumPlanarTuple T e owner)
    (hu : ¬ VacuumPlanarTupleRegular D u) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ Real.exp (-σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) *
      ∏ v, Real.exp (σ * (u.val.1 v).edges.card) := by
  obtain ⟨v, hv⟩ := (vacuumPlanarTuple_existsUnique_firstLarge D u hu).exists
  obtain ⟨P, hP, hlarge⟩ := hv.1
  have hcard : (u.val.1 v).edges.card = rgPlanarPatternSize P := by
    rw [hP]
    exact rgPlanarPatternEdges_card P
  have hsize := Finset.single_le_sum
    (s := Finset.univ) (f := fun w => ((u.val.1 w).edges.card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v)
  rw [hcard] at hsize
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.one_le_exp
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (hlarge.trans hsize) hσ
  linarith only [h, show -σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) =
    -(σ * (min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))) by ring]

/-- Bound the signed omission at a fixed ordered source word. Orders,
allocations and every positive emitted degree are summed on the same
history carrier as the smooth bare planar chart. -/
theorem physicalT3_uvPlanarChartSeries_sub_regular_norm_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    {σ B : ℝ} (hσ : 0 ≤ σ) :
    let I := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T e owner),
      {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let regular : Set I := {i | VacuumPlanarTupleRegular D i.2.2.1}
    let reserve (i : I) := ∏ v, Real.exp (σ * (i.2.2.1.val.1 v).edges.card)
    ∀ row : I → SourcedJetChart (torusFirstStepModePeriodLattice T),
      Summable (fun i => reserve i * ‖row i‖) →
      (∑' i, reserve i * ‖row i‖) ≤ B →
      ‖(∑' i, row i) - ∑' i : regular, row i.val‖ ≤
        Real.exp (-σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) * B := by
  intro I regular reserve row hmass hcap
  have hone (i : I) : 1 ≤ reserve i := by
    dsimp only [reserve]
    rw [← Real.exp_sum]
    exact Real.one_le_exp (Finset.sum_nonneg fun _ _ => mul_nonneg hσ (Nat.cast_nonneg _))
  have hnorm : Summable (fun i => ‖row i‖) :=
    hmass.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => le_mul_of_one_le_left
      (norm_nonneg _) (hone i))
  have hsplit := hnorm.of_norm.tsum_subtype_add_tsum_subtype_compl regular
  rw [← hsplit, add_sub_cancel_left]
  let gain := Real.exp (-σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
  have hg : 0 ≤ gain := Real.exp_nonneg _
  have htail : Summable (fun i : ↥regularᶜ => ‖row i.val‖) :=
    hnorm.comp_injective Subtype.val_injective
  have hreserved : Summable (fun i : ↥regularᶜ => reserve i.val * ‖row i.val‖) :=
    hmass.comp_injective Subtype.val_injective
  refine (norm_tsum_le_tsum_norm htail).trans ?_
  calc
    (∑' i : ↥regularᶜ, ‖row i.val‖) ≤
        ∑' i : ↥regularᶜ, gain * (reserve i.val * ‖row i.val‖) := by
      apply htail.tsum_le_tsum _ (hreserved.mul_left gain)
      intro i
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (planarFieldOmission_weight_le D i.val.2.2.1 i.property hσ)
    _ = gain * ∑' i : ↥regularᶜ, reserve i.val * ‖row i.val‖ := tsum_mul_left
    _ ≤ gain * B := mul_le_mul_of_nonneg_left
      ((hmass.tsum_subtype_le _ _ (fun i => mul_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans
        (hone i)) (norm_nonneg _))).trans hcap) hg

end TiltedIsing.Impl.RG.Packet3
