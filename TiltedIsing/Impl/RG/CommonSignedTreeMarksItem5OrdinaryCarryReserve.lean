-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass

import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # The scale reserve of one inherited ordinary occurrence -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The pure carry pays the normalization and dimensional change on the
original row. It keeps the absolute mass of each inherited occurrence
separate, before projecting into a kernel. -/
theorem weight_normalize_halve_le (i : Item5OrdinaryRow) (ζ : ℂ)
    (hζ : ‖ζ - 1‖ ≤ 1 / 96) (hEven : Even (i.1 + 1)) (hn : 2 ≤ i.1 + 1)
    (hi : jetIrrelevantWord i.2.1) (κ b s : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s) :
    i.weight κ b (s / 2) (s / 2) * ‖ζ⁻¹ ^ ((i.1 + 1) / 2)‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * i.weight κ b s s := by
  let n := i.1 + 1
  let m := jetWordOrder i.2.1
  let c := (13 / 25 : ℝ)
  let α := ‖ζ⁻¹ ^ (n / 2)‖
  let d (t : ℝ) : ℝ := t ^ ((n : ℝ) / 2 - 2)
  let L (t : ℝ) := Real.exp (κ * wickSpatialLength (wickSpatialSites t i.2.2.val))
  have hGain : shortMemoryLocalizationGain n ≤ m := by
    by_cases h₂ : n = 2
    · simpa only [shortMemoryLocalizationGain, h₂, ite_true] using hi.2.1 h₂
    by_cases h₄ : n = 4
    · simpa [shortMemoryLocalizationGain, h₄, m] using hi.2.2 h₄
    simp only [shortMemoryLocalizationGain, h₂, h₄, ite_false, zero_le]
  have hDim : d (s / 2) * α * (1 / 2 : ℝ) ^ m ≤ c * d s :=
    jetCarry_dimensional_factor ζ hζ s hs n m hEven hn hGain
  have hL : L (s / 2) ≤ L s := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs i.2.2.val) hκ)
  have hscale : (s / 2) ^ m = s ^ m * (1 / 2 : ℝ) ^ m := by
    rw [← mul_pow, div_eq_mul_inv]
    norm_num
  have hbound :
      (b ^ n * d (s / 2)) * ((s / 2) ^ m * L (s / 2)) * α ≤
        c * (b ^ n * d s) * (s ^ m * L s) := by
    rw [hscale]
    calc
      _ = (b ^ n * s ^ m) * ((d (s / 2) * α * (1 / 2 : ℝ) ^ m) * L (s / 2)) := by ring
      _ ≤ (b ^ n * s ^ m) * ((c * d s) * L s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hDim hL (Real.exp_nonneg _) (by
          dsimp only [c, d]
          positivity)) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal jetCarry_reserve_le_rpow) _)
  change ENNReal.ofReal (b ^ n * d (s / 2)) * (n.factorial : ENNReal)⁻¹ *
    ENNReal.ofReal ((s / 2) ^ m * L (s / 2)) * ‖ζ⁻¹ ^ (n / 2)‖ₑ ≤
      ENNReal.ofReal c * (ENNReal.ofReal (b ^ n * d s) * (n.factorial : ENNReal)⁻¹ *
        ENNReal.ofReal (s ^ m * L s))
  have hW (t : ℝ) (ht : 0 ≤ t) : 0 ≤ b ^ n * d t :=
    mul_nonneg (pow_nonneg hb _) (Real.rpow_nonneg ht _)
  have hJ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t ^ m * L t :=
    mul_nonneg (pow_nonneg ht _) (Real.exp_nonneg _)
  have hc : 0 ≤ c := by norm_num [c]
  rw [← ofReal_norm (ζ⁻¹ ^ (n / 2))]
  calc
    _ = (n.factorial : ENNReal)⁻¹ *
        ENNReal.ofReal ((b ^ n * d (s / 2)) * ((s / 2) ^ m * L (s / 2)) * α) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (hW _ (by positivity)) (hJ _ (by positivity))),
        ENNReal.ofReal_mul (hW _ (by positivity))]
      dsimp only [α]
      ac_rfl
    _ ≤ (n.factorial : ENNReal)⁻¹ * ENNReal.ofReal (c * (b ^ n * d s) * (s ^ m * L s)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hbound) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc (hW _ hs.le)), ENNReal.ofReal_mul hc]
      ac_rfl

/-- The normalized direct carry loses no constant per shell on a mass
of inherited ordinary occurrences supported in even irrelevant sectors. -/
theorem mass_normalize_halve_le_of_support (A : Item5OrdinaryRow → ENNReal) (ζ : ℂ)
    (hζ : ‖ζ - 1‖ ≤ 1 / 96) (κ b s : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hA : ∀ i, A i ≠ 0 → Even (i.1 + 1) ∧ jetIrrelevantWord i.2.1) :
    mass (fun i => ‖ζ⁻¹ ^ ((i.1 + 1) / 2)‖ₑ * A i) κ b (s / 2) (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * mass A κ b s s := by
  unfold mass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true, mul_zero, le_refl]
  by_cases hzero : A i = 0
  · simp only [hzero, mul_zero, ite_self, le_refl]
  obtain ⟨he, hir⟩ := hA i hzero
  simp only [hi, ite_false, ← mul_assoc]
  exact mul_le_mul_left (i.weight_normalize_halve_le ζ hζ he (by omega) hir κ b s hκ hb hs) _

end Item5OrdinaryRow

namespace Item5OrdinaryTrimAddress

/-- Every canonical trim probe has zero weight on a relevant ordinary
output. This holds column by column, prior to summing any occurrence. -/
theorem canonicalProbe_weight_eq_zero_of_not_irrelevant (D : KernelChart) (j n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (i : Item5OrdinaryTrimAddress)
    (ha : ¬ jetIrrelevantWord a) :
    (canonicalProbe D j n a x i).weight = 0 := by
  rcases i with _ | i
  · simp only [canonicalProbe, ha, ite_false]
  · change (i.correction D j).value n a x = 0
    have h := congrArg (fun K : JetKernel D.p => K.value n a x)
      (i.correction_isIrrelevant D j).retainIrrelevant_eq
    simpa only [JetKernel.retainIrrelevant, ha, ite_false] using h.symm

/-- The canonical low column annihilates an irrelevant input row even
when its complete occurrences are kept as separate addresses. -/
theorem canonicalProbe_low_weight_eq_zero (D : KernelChart) (F : Item5JointWindow) (j n : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Item5OrdinaryRow) (hi : i ∈ Item5OrdinaryRow.window F j)
    (hir : jetIrrelevantWord i.2.1) :
    (canonicalProbe D j n a x (.inr i)).weight = 0 := by
  have hIr := i.basis_isIrrelevant D.p hir
  have h := D.item5FiniteOrdinaryTrim_eq_of_isIrrelevant F j hIr
  rw [D.item5FiniteOrdinaryTrim_eq_correction F j hv, hIr.retainIrrelevant_eq,
    D.item5OrdinaryCorrection_basis F j hv i hi] at h
  have hvalue := congrArg (fun K : JetKernel D.p => K.value n a x) h
  change (i.basis D.p).value n a x + (i.correction D j).value n a x =
    (i.basis D.p).value n a x at hvalue
  change (i.correction D j).value n a x = 0
  exact add_left_cancel (hvalue.trans (add_zero _).symm)

/-- Irrelevant support persists when each probe reads an absolute
occurrence mass on the corresponding input row. -/
theorem probeMass_eq_zero_of_not_irrelevant (D : KernelChart) (F : Item5JointWindow)
    (j : ℕ) (A : Item5OrdinaryRow → ENNReal) (r : Item5OrdinaryRow)
    (h : ¬ jetIrrelevantWord r.2.1) :
    probeMass D F j A r = 0 := by
  have hzero (i : Item5OrdinaryRow) : r.read (i.correction D j) = 0 :=
    canonicalProbe_weight_eq_zero_of_not_irrelevant D j _ r.2.1 r.2.2.val (.inr i) h
  rw [probeMass_eq]
  simp only [h, ite_false, hzero, enorm_zero, zero_mul, Finset.sum_const_zero, zero_add]

end Item5OrdinaryTrimAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Ordinary addresses in every positive prefix have irrelevant support
occurrence by occurrence, including on a mixed chronological cursor. -/
theorem addressRemainder_succ_ordinary_relevant_zero (B : Item5PrimitivePrefix D)
    (j : ℕ) (r : Item5OrdinaryRow) (h : ¬ jetIrrelevantWord r.2.1)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (B.addressRemainder (j + 1) r.slot).cutoffMass F w = 0 := by
  rw [addressRemainder_succ_ordinary_cutoffMass]
  exact Item5OrdinaryTrimAddress.probeMass_eq_zero_of_not_irrelevant D F.1 j _ r h

/-- The same occurrence-level support holds for the difference of
adjacent chronological cursors. -/
theorem addressRemainderChange_succ_ordinary_relevant_zero (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (r : Item5OrdinaryRow) (h : ¬ jetIrrelevantWord r.2.1)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w = 0 := by
  rw [addressRemainderChange_succ_ordinary_cutoffMass]
  exact Item5OrdinaryTrimAddress.probeMass_eq_zero_of_not_irrelevant D F.1 j _ r h

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
