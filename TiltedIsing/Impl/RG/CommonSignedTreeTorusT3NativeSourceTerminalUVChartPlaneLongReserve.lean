-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # Length and endpoint size reserves on long regular planar lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The sum of endpoint cardinality and selected planar line length
pays for the long cutoff using the original two weights. -/
theorem physicalFieldRegularPlaneFast_longWeight_le_of_size_and_selectedLength
    {T : RGTorusShape} {k : ℕ} {P : Fin (k+1) → TorusFirstTreesPlanarInput}
    {s H σ τ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hHpos : 0 < H) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (g : UVPlaneFastTupleHistory P)
    (hSystole : (T.scale : ℝ) / (24*H) ≤ 2 * (∑ v, ((P v).edges.card : ℝ)) + g.selectedLength) :
    let rate := min (τ * Real.sqrt (1 / (48*H))) (σ / (96*H))
    Real.exp (rate * Real.sqrt ((T.scale : ℝ)*s)) ≤
      (∏ v, Real.exp (σ * (P v).edges.card)) * Real.exp (τ * Real.sqrt (s*g.length)) := by
  intro rate
  let size := ∑ v, ((P v).edges.card : ℝ)
  have hSize : 0 ≤ size := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSelected : g.selectedLength ≤ g.length := by
    unfold UVPlaneFastTupleHistory.length
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => vacuumInputConnectingLength_nonneg _)
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hl : (T.scale : ℝ) / (48*H) ≤ g.selectedLength
  · have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hl.trans hSelected) hs)
    have hr : Real.sqrt (1 / (48*H)) * Real.sqrt ((T.scale : ℝ) * s) ≤ Real.sqrt (s * g.length) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (48*H))]
      convert hroot using 2
      ring
    have hrate : rate ≤ τ * Real.sqrt (1 / (48*H)) := min_le_left _ _
    calc
      _ ≤ (τ * Real.sqrt (1 / (48*H))) * Real.sqrt ((T.scale : ℝ)*s) :=
        mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _)
      _ ≤ τ * Real.sqrt (s*g.length) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr hτ
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hσ hSize)
  · have hSystole : (T.scale : ℝ) / (24*H) ≤ 2 * size + g.selectedLength := hSystole
    have hdiv : (T.scale : ℝ) / (24*H) = 2 * ((T.scale : ℝ) / (48*H)) := by ring_nf
    rw [hdiv] at hSystole
    have hh : (T.scale : ℝ) / (48*H) = 2 * ((T.scale : ℝ) / (96*H)) := by ring_nf
    have hsiz : (T.scale : ℝ) / (96*H) ≤ size := by linarith [lt_of_not_ge hl]
    have hN₁ : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast Nat.succ_le_of_lt T.scale.property
    have hN : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
    have hroot : Real.sqrt ((T.scale : ℝ)*s) ≤ (T.scale : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨hN, ?_⟩
      calc
        _ ≤ (T.scale : ℝ) * 1 := mul_le_mul_of_nonneg_left hs₁ hN
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hN₁ hN
    have hrate : rate ≤ σ / (96*H) := min_le_right _ _
    calc
      _ ≤ (σ / (96*H)) * Real.sqrt ((T.scale : ℝ)*s) :=
        mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _)
      _ ≤ (σ / (96*H)) * (T.scale : ℝ) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = σ * ((T.scale : ℝ) / (96*H)) := by ring
      _ ≤ σ * size := mul_le_mul_of_nonneg_left hsiz hσ
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hτ (Real.sqrt_nonneg _))

/-- On the original regular planar fibre the long cutoff spends the
selected-line reserve or the endpoint-size reserve. The latter also
covers a change in the choice of internal connecting trees. -/
theorem physicalFieldRegularPlaneFast_longWeight_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u})
    {s H σ τ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (g : UVPlaneFastTupleHistory u.val.val.1) :
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let E := (physicalFieldRegularPlaneFastHistory_equiv D hT word owner u).choose
    let h := E.symm g
    let a : PhysicalFieldRegularAllocatedHistory D T word k 1 :=
      ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
    let lift := (a.planarLiftEquiv hT).symm ⟨u,rfl⟩
    let rate := min (τ * Real.sqrt (1 / (48*H))) (σ / (96*H))
    vacuumTreeSystole T / 4 ≤ a.treeLength hT lift →
    Real.exp (rate * Real.sqrt ((T.scale : ℝ)*s)) ≤
      (∏ v, Real.exp (σ * (u.val.val.1 v).edges.card)) * Real.exp (τ * Real.sqrt (s*g.length)) := by
  intro p E h a lift rate hLong
  have hHpos : 0 < H := D.shapeConstant_pos.trans_le hH
  have hLength := (physicalFieldRegularPlaneFastHistory_equiv D hT word owner u).choose_spec h |>.2
  change a.treeLength hT lift ≤ (∑ v, 2 * ((u.val.val.1 v).edges.card : ℝ)) +
    (E h).selectedLength at hLength
  rw [E.apply_symm_apply g] at hLength
  have hSystole := (vacuumTreeSystole_quarter_ge D hT hH).trans (hLong.trans hLength)
  rw [← Finset.mul_sum] at hSystole
  exact physicalFieldRegularPlaneFast_longWeight_le_of_size_and_selectedLength
    hs hs₁ hHpos hσ hτ g hSystole

end TiltedIsing.Impl.RG.Packet3
