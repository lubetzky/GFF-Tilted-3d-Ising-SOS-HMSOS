-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProbeTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsOrdinaryUniformData

/-! # Item 5 correction columns on the physical Taylor charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- One bound on the joined correction-column mass works on every physical
Taylor chart. This supplies the correction constant in the chronological
Item 5 ordinary estimate before selecting the native chart. -/
theorem Item5OrdinaryRow.physical_correction_joinedMass_bound :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : AdaptedInfraredCutoffData) (b : ℝ), 1 ≤ b →
        ∀ (j : ℕ) (i : Item5OrdinaryRow),
          let D := physicalKernelChart A false
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          wickJoinedNormAt (i.correction D j) κ b t ≤
            ENNReal.ofReal C * i.weight κ b s t := by
  obtain ⟨hValid, cap, hcap, hTrim⟩ := physical_ordinaryUniformTrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hTrim⟩ := hTrim κ hκ hk
  refine ⟨C + 2, by positivity, ?_⟩
  intro A b hb j i D s t
  have hMem : D ∈ {D | ∃ A : AdaptedInfraredCutoffData, D = physicalKernelChart A false} :=
    ⟨A, rfl⟩
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have ht₀ : 0 ≤ t := ht ▸ (by positivity : 0 ≤ s / 2)
  let B := i.basis D.p
  let W := i.weight κ b s t
  have hB : (wickJoinedReweight B κ s).pretrimNorm κ b s ≤ W := by
    change _ ≤ i.weight κ b s t
    rw [ht]
    exact i.basis_joinedPretrim_le D.p κ b s hs.le
  have hJoined : wickJoinedNormAt B κ b t ≤ W := by
    rw [ht]
    exact (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs).trans hB
  have hPlain := (pretrimNorm_le_joinedReweight B κ b s hκ.le hs.le).trans hB
  have hRem := (hTrim D hMem).1 b hb j (hValid D hMem j) B (hPlain.trans_lt (i.weight_lt_top ..))
  have hRemJoined : wickJoinedNormAt (D.rem (j + 1) B) κ b t ≤ ENNReal.ofReal C * W + W := by
    let sampler : JetSamplingKernel := D.sampler
    have h := wickJoinedNormAt_trim_le_normAt_add_high B D.shell (j + 1) κ b t ht₀
    change wickJoinedNormAt (D.rem (j + 1) B) κ b t ≤
      (D.rem (j + 1) B).normAt κ b t + wickJoinedHighMassAt B κ b t at h
    exact h.trans (add_le_add (hRem.trans (mul_le_mul_right hPlain _))
      ((wickJoinedHighMassAt_le_joinedNormAt B κ b t).trans hJoined))
  have hKeep : wickJoinedNormAt B.retainIrrelevant κ b t ≤ W := by
    have he : wickJoinedReweight B.retainIrrelevant κ t =
        (wickJoinedReweight B κ t).retainIrrelevant := by
      apply JetKernel.ext_value
      funext n a x
      simp only [wickJoinedReweight, JetKernel.retainIrrelevant, mul_ite, mul_zero]
    rw [← wickJoinedReweight_normAt _ _ _ _ ht₀, he]
    exact (JetKernel.retainIrrelevant_normAt_le _ _ _ _).trans
      ((wickJoinedReweight_normAt _ _ _ _ ht₀).le.trans hJoined)
  unfold correction
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans ?_
  rw [wickJoinedNormAt_neg, ENNReal.ofReal_add hC.le (by norm_num : (0 : ℝ) ≤ 2), add_mul]
  refine (add_le_add hRemJoined hKeep).trans ?_
  rw [add_assoc]
  norm_num [two_mul]
  exact le_rfl

namespace Item5OrdinaryTrimAddress

/-- The ordinary chronological estimate uses one constant for the
absolute probe mass on the whole physical Taylor family. -/
theorem physical_summedProbeMass_bound :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : AdaptedInfraredCutoffData) (b : ℝ), 1 ≤ b →
        ∀ (j : ℕ) (F : Item5JointWindow) (W : Item5OrdinaryRow → ENNReal),
          let D := physicalKernelChart A false
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          Item5OrdinaryRow.mass (probeMass D F j W) κ b t t ≤
            ENNReal.ofReal C * Item5OrdinaryRow.mass W κ b s t := by
  obtain ⟨cap, hcap, hCols⟩ := Item5OrdinaryRow.physical_correction_joinedMass_bound
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hCols⟩ := hCols κ hκ hk
  refine ⟨1 + C, by positivity, ?_⟩
  intro A b hb j F W D s t
  have hCols := hCols A
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hCarry : Item5OrdinaryRow.mass
      (fun u => if jetIrrelevantWord u.2.1 then W u else 0) κ b t t ≤
        Item5OrdinaryRow.mass W κ b s t := by
    have hPoint (i : Item5OrdinaryRow) :
        (if jetIrrelevantWord i.2.1 then W i else 0) ≤ W i := by
      split
      · rfl
      · exact bot_le
    apply (Item5OrdinaryRow.mass_mono hPoint κ b t t).trans
    unfold Item5OrdinaryRow.mass
    apply ENNReal.tsum_le_tsum
    intro i
    split
    · rfl
    · rw [ht]
      exact mul_le_mul_left (i.weight_halve_le κ b s hκ.le hs) _
  have hDegree (i : Item5OrdinaryRow) (hi : i ∈ Item5OrdinaryRow.window F j) : i.1 ≠ 0 := by
    have h := (Finset.mem_sigma.mp hi).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> omega
  have hLow :
      (∑ i ∈ Item5OrdinaryRow.window F j, W i * wickJoinedNormAt (i.correction D j) κ b t) ≤
        ENNReal.ofReal C * Item5OrdinaryRow.mass W κ b s t := by
    calc
      _ ≤ ∑ i ∈ Item5OrdinaryRow.window F j,
          ENNReal.ofReal C * (if i.1 = 0 then 0 else i.weight κ b s t * W i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [ite_eq_right (hDegree i hi)]
        calc
          _ ≤ W i * (ENNReal.ofReal C * i.weight κ b s t) :=
            mul_le_mul_right (hCols b hb j i) _
          _ = _ := by ac_rfl
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
  change Item5OrdinaryRow.mass (fun u => probeMass D F j W u) κ b t t ≤ _
  simp_rw [probeMass_eq D F j W]
  rw [Item5OrdinaryRow.mass_add, Item5OrdinaryRow.mass_sum,
    ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add hCarry (le_trans (le_of_eq ?_) hLow)
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ u : Item5OrdinaryRow, ‖u.read (i.correction D j)‖ₑ * W i =
    W i * ‖u.read (i.correction D j)‖ₑ from fun _ => mul_comm _ _]
  rw [Item5OrdinaryRow.mass_mul, Item5OrdinaryRow.mass_read]

end Item5OrdinaryTrimAddress

end TiltedIsing.Impl.RG.Packet3
