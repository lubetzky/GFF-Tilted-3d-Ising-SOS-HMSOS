-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exhaust the auxiliary jet positions at fixed original site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

private theorem vacuumPlanarSpatialRestrict_tendsto (U : SourceWord → Raw)
    (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
    Tendsto (fun V : Finset Pt => vacuumPlanarSpatialRestrict V U w n a z) atTop (𝓝 (U w n a z)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Finset.univ.image z)] with V hV
  exact (ite_eq_left (fun j => hV (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm

/-- Exhaust the correction and native positions with the same
finite sections at a fixed original site window. The limit is the
whole signed corrected row sum of that window. Both restrictions are
dominated by the same expanded envelope, including the carry
and the unary two-mark contact. -/
theorem vacuumPlanarSpatial_nativeRows_tendsto_of_expandedCorrection
    {p : Fin 2 → ℝ × ℝ} (T : RGTorusShape)
    (gc g : JetKernelOneStepPairingData p) (U E : SourceWord → Raw) (e : CoefficientRgEdge)
    (hU : ∀ w n a z, ‖U w n a z‖ ≤ ‖E w n a z‖)
    (hHistory : ∀ (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family gc.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => E (subword w owner j))) (a ∘ σ) (z ∘ σ) i‖)) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    let J := Γ × BulkVacuumRowIndex 2
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let UV (V : Finset Pt) :=
      vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    (∀ w, w.length ≤ 2 → ∀ n a z, Summable (vacuumPlanarCorrectionRootEnvelope gc E w (n+2) a z)) →
    Summable (fun j : J => ‖bulkVacuumBBFRow g B (word j.1) j.2‖) →
    Tendsto (fun V : Finset Pt => ∑' j : J, bulkVacuumBBFRow g (UV V) (word j.1) j.2) atTop
      (𝓝 (∑' j : J, bulkVacuumBBFRow g (orderedField gc U) (word j.1) j.2)) := by
  intro Γ word J B UV hRoot hMass
  have hRestrict (V : Finset Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
      ‖vacuumPlanarSpatialRestrict V U w n a z‖ ≤ ‖E w n a z‖ := by
    unfold vacuumPlanarSpatialRestrict
    split
    · exact hU _ _ _ _
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  have hWord (w : SourceWord) (hw : w.length ≤ 2) (n : ℕ) (a : Fin (n+2) → JetLeg)
      (z : Fin (n+2) → Pt) :=
    vacuumPlanar_orderedField_limit_of_expandedEnvelope gc
      (fun V => vacuumPlanarSpatialRestrict V U) U E w (n+2) a z
      (vacuumPlanarSpatialRestrict_tendsto U) hRestrict hU (hHistory w) (hRoot w hw n a z)
  let I (F : SourceWord → Raw) : SourceWord → Raw :=
    fun w n a z => if w.length ≤ 2 ∧ 2 ≤ n then F w n a z else 0
  have hEq (F : SourceWord → Raw) (j : J) :
      bulkVacuumBBFRow g (I F) (word j.1) j.2 = bulkVacuumBBFRow g F (word j.1) j.2 := by
    rcases j with ⟨γ,r,d,owner,z,h⟩
    dsimp only [bulkVacuumBBFRow]
    congr 2
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    unfold sourceRGRawMaskedInput
    split
    · refine ite_eq_left ⟨?_, ?_⟩
      · unfold subword
        exact (List.length_filterMap_le _ _).trans_eq (by simp [word])
      · rw [d.length i]
        omega
    · rfl
  have hlim (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
      Tendsto (fun V => I (UV V) w n a z) atTop (𝓝 (I (orderedField gc U) w n a z)) := by
    by_cases h : w.length ≤ 2 ∧ 2 ≤ n
    · obtain ⟨n,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      simp only [I, ite_eq_left h]
      apply (hWord w h.1 n a z).2.congr'
      filter_upwards [eventually_ge_atTop (Finset.univ.image z)] with V hV
      exact (ite_eq_left (fun j => hV (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
    · simpa only [I, ite_eq_right h] using (tendsto_const_nhds : Tendsto (fun _ : Finset Pt => (0 : ℂ)) atTop (𝓝 0))
  have hDom (V : Finset Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
      ‖I (UV V) w n a z‖ ≤ ‖B w n a z‖ := by
    by_cases h : w.length ≤ 2 ∧ 2 ≤ n
    · obtain ⟨n,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      simp only [I, ite_eq_left h, UV, vacuumPlanarSpatialRestrict]
      split
      · refine ((hWord w h.1 n a z).1 V).trans ?_
        simpa only [B, vacuumPlanarCorrectedCoefficientEnvelope, Complex.norm_real] using
          Real.le_norm_self (∑' i, vacuumPlanarCorrectionRootEnvelope gc E w (n+2) a z i)
      · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
    · simp [I, h]
  refine tendsto_tsum_of_dominated_convergence hMass (fun j => ?_) (Eventually.of_forall fun V j => ?_)
  · rw [← hEq (orderedField gc U) j]
    exact (bulkVacuumBBFRow_tendsto_of_coefficients g (fun V => I (UV V))
      (I (orderedField gc U)) (word j.1) j.2 hlim).congr'
      (Eventually.of_forall (fun V => hEq (UV V) j))
  · rw [← hEq (UV V) j]
    exact bulkVacuumBBFRow_norm_le_of_coefficients g _ B (word j.1) j.2 (hDom V)

end TiltedIsing.Impl.RG.Packet3

