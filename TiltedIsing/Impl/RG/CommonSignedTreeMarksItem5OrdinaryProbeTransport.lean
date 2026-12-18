-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProbeMass

/-! # Absolute mass through the finite ordinary probes -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The ordinary coefficient query for this anchored field row. -/
@[expose] def slot (i : Item5OrdinaryRow) : Item5RemainderSlot :=
  ⟨[], i.1 + 1, i.2.1, i.2.2.val⟩

/-- Sum positive coefficient masses in ordinary field degree at least
two. The caller can retain individual centered Wick occurrences in
each coefficient mass. -/
@[expose] noncomputable def mass (A : Item5OrdinaryRow → ENNReal) (κ b s t : ℝ) : ENNReal :=
  ∑' i : Item5OrdinaryRow, if i.1 = 0 then 0 else i.weight κ b s t * A i

theorem mass_mono {A B : Item5OrdinaryRow → ENNReal} (h : ∀ i, A i ≤ B i) (κ b s t : ℝ) :
    mass A κ b s t ≤ mass B κ b s t := by
  apply ENNReal.tsum_le_tsum
  intro i
  split
  · rfl
  · exact mul_le_mul_right (h i) _

theorem mass_add (A B : Item5OrdinaryRow → ENNReal) (κ b s t : ℝ) :
    mass (fun i => A i + B i) κ b s t = mass A κ b s t + mass B κ b s t := by
  rw [mass, mass, mass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  split_ifs <;> simp only [zero_add, mul_add]

theorem mass_mul (A : Item5OrdinaryRow → ENNReal) (c : ENNReal) (κ b s t : ℝ) :
    mass (fun i => c * A i) κ b s t = c * mass A κ b s t := by
  rw [mass, mass, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  split_ifs
  · rw [mul_zero]
  · ac_rfl

theorem mass_sum {I : Type} (S : Finset I) (A : I → Item5OrdinaryRow → ENNReal) (κ b s t : ℝ) :
    mass (fun i => ∑ j ∈ S, A j i) κ b s t = ∑ j ∈ S, mass (A j) κ b s t := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj, mass_add, ih]

/-- The joined norm of a covariant kernel is the same row sum evaluated
on its coefficient magnitudes. -/
theorem mass_read (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (κ b s : ℝ) :
    mass (fun i => ‖i.read K‖ₑ) κ b s s = wickJoinedNormAt K κ b s := by
  rw [mass, ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, tsum_zero, zero_add]
  unfold wickJoinedNormAt
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [weight, read, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  exact mul_assoc _ _ _

theorem weight_halve_le (i : Item5OrdinaryRow) (κ b s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) :
    i.weight κ b (s / 2) (s / 2) ≤ i.weight κ b s (s / 2) := by
  unfold weight
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs _) hκ)

end Item5OrdinaryRow

namespace Item5OrdinaryTrimAddress

/-- Sum the absolute probe coefficients against their own input masses.
The low columns include the full signed projection of a single
anchored word. Distinct incoming occurrences retain their own masses. -/
@[expose] noncomputable def probeMass (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (A : Item5OrdinaryRow → ENNReal) (u : Item5OrdinaryRow) : ENNReal :=
  ∑ i ∈ window F j,
    ‖(canonicalProbe D j u.slot.degree u.slot.legs u.slot.positions i).weight‖ₑ *
      match i with
      | .inl _ => A u
      | .inr r => A r

/-- The finite trim has one direct carry and one contribution from each
selected anchored low column. -/
theorem probeMass_eq (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (A : Item5OrdinaryRow → ENNReal) (u : Item5OrdinaryRow) :
    probeMass D F j A u =
      (if jetIrrelevantWord u.2.1 then A u else 0) +
        ∑ i ∈ Item5OrdinaryRow.window F j, ‖u.read (i.correction D j)‖ₑ * A i := by
  unfold probeMass window
  rw [Finset.sum_disjSum, Fintype.sum_unique]
  change ‖(if jetIrrelevantWord u.2.1 then (1 : ℂ) else 0)‖ₑ * A u +
    (∑ i ∈ Item5OrdinaryRow.window F j, ‖u.read (i.correction D j)‖ₑ * A i) = _
  by_cases h : jetIrrelevantWord u.2.1
  · simp only [h, ite_true, enorm_one, one_mul]
  · simp only [h, ite_false, enorm_zero, zero_mul]

/-- The joined pretrim mass controls the sum of absolute probe masses
at the outgoing scale. This is a bound on separated columns and can be
used before summing the complete centered Wick occurrences. -/
theorem summedProbeMass_bound (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        D.sampler.Valid D.shell (j + 1) →
        ∀ (F : Item5JointWindow) (A : Item5OrdinaryRow → ENNReal),
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          Item5OrdinaryRow.mass (probeMass D F j A) κ b t t ≤
            ENNReal.ofReal C * Item5OrdinaryRow.mass A κ b s t := by
  obtain ⟨cap, hcap, hCols⟩ := Item5OrdinaryRow.correction_joinedMass_bound D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hCols⟩ := hCols κ hκ hk
  refine ⟨1 + C, by positivity, ?_⟩
  intro b hb j hv F A s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hCarry : Item5OrdinaryRow.mass
      (fun u => if jetIrrelevantWord u.2.1 then A u else 0) κ b t t ≤
        Item5OrdinaryRow.mass A κ b s t := by
    have hPoint (i : Item5OrdinaryRow) :
        (if jetIrrelevantWord i.2.1 then A i else 0) ≤ A i := by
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
      (∑ i ∈ Item5OrdinaryRow.window F j, A i * wickJoinedNormAt (i.correction D j) κ b t) ≤
        ENNReal.ofReal C * Item5OrdinaryRow.mass A κ b s t := by
    calc
      _ ≤ ∑ i ∈ Item5OrdinaryRow.window F j,
          ENNReal.ofReal C * (if i.1 = 0 then 0 else i.weight κ b s t * A i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [ite_eq_right (hDegree i hi)]
        calc
          _ ≤ A i * (ENNReal.ofReal C * i.weight κ b s t) :=
            mul_le_mul_right (hCols b hb j hv i) _
          _ = _ := by ac_rfl
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
  change Item5OrdinaryRow.mass (fun u => probeMass D F j A u) κ b t t ≤ _
  simp_rw [probeMass_eq D F j A]
  rw [Item5OrdinaryRow.mass_add, Item5OrdinaryRow.mass_sum,
    ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add hCarry (le_trans (le_of_eq ?_) hLow)
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ u : Item5OrdinaryRow, ‖u.read (i.correction D j)‖ₑ * A i =
    A i * ‖u.read (i.correction D j)‖ₑ from fun _ => mul_comm _ _]
  rw [Item5OrdinaryRow.mass_mul, Item5OrdinaryRow.mass_read]

end Item5OrdinaryTrimAddress

end TiltedIsing.Impl.RG.Packet3
