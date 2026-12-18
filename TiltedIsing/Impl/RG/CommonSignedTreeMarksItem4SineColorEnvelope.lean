-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineNormalBranch

/-! # Actual complete-colour profiles for sine input components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The complete-label slice is the anchored sector norm in joined spatial units. -/
theorem item4_childLabelSlice_eq_sector {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (hs : 0 ≤ s) {n : ℕ} (l : Fin (n + 2) → JetLeg) :
    wickChildLabelSlice K κ s l = (wickJoinedReweight K κ s).sectorNorm κ s (n + 1) l := by
  rw [(wickJoinedReweight K κ s).sectorNorm_eq_at κ s (n + 1) l 0]
  unfold wickChildLabelSlice
  apply tsum_congr
  intro z
  simp only [add_zero, JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs]
  congr 1
  rw [← mul_assoc ‖(wickJoinedReweight K κ s).value (n + 2) l z.val‖,
    mul_right_comm ‖(wickJoinedReweight K κ s).value (n + 2) l z.val‖,
    wickJoinedReweight_norm_mul]
  ring

/-- The ordinary child part of the signed sine component bound uses
exactly the complete-colour partition of the joined input norm. -/
theorem item4_sineOrdinaryColorMass_le_of_joined {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s) (m : ℝ) (hm : 0 ≤ m)
    (hK : wickJoinedNormAt K κ b s ≤ ENNReal.ofReal m)
    (n : ℕ) (c : Fin (n + 2) → Bool) :
    (∑ l : Fin (n + 2) → JetLeg, if jetKernelOneStepWordColorMask c l then
      sineBranchDegreeWeight b s (n + 2) * wickChildLabelBudget K κ s l else 0) ≤
      item4ColorProfile n c * m := by
  let L := wickJoinedReweight K κ s
  let z (l : Fin (n + 2) → JetLeg) : ENNReal :=
    if jetKernelOneStepWordColorMask c l then L.sectorNorm κ s (n + 1) l else 0
  let E := b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hfin l : z l ≠ ⊤ := by
    unfold z
    split_ifs
    · rw [← item4_childLabelSlice_eq_sector K κ s hs.le]
      exact (wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs
        (hK.trans_lt ENNReal.ofReal_lt_top) n l).ne
    · exact ENNReal.zero_ne_top
  have heq (l : Fin (n + 2) → JetLeg) :
      (if jetKernelOneStepWordColorMask c l then
        sineBranchDegreeWeight b s (n + 2) * wickChildLabelBudget K κ s l else 0) =
          (E / ((n + 2).factorial : ℝ)) * (z l).toReal := by
    unfold z
    split_ifs
    · simp only [sineBranchDegreeWeight, E, wickChildLabelBudget, item4_childLabelSlice_eq_sector K κ s hs.le,
        Nat.cast_add, Nat.cast_ofNat, L]
    · simp only [ENNReal.toReal_zero, mul_zero]
  simp_rw [heq]
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun l _ => hfin l)]
  have hmass :
      (E / ((n + 2).factorial : ℝ)) * (∑ l, z l).toReal =
        (ENNReal.ofReal E * L.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask c)).toReal := by
    unfold JetKernel.maskedDegreeNorm
    rw [tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hE,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, mul_assoc]
  rw [hmass, (item4_exists_colorPartition n).choose_spec.2, mul_left_comm, ENNReal.toReal_mul]
  change item4ColorProfile n c * (item4JoinedDegreeMass K κ b s n).toReal ≤ _
  apply mul_le_mul_of_nonneg_left _ (item4ColorProfile_nonneg n c)
  simpa only [ENNReal.toReal_ofReal hm] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((item4_joinedDegreeMass_le_joinedNorm K κ b s hs.le n).trans hK)

/-- For a sine slope, keep its two ordered label slices and replace only
the absolute scalar coefficient and the displacement radius by bounds. -/
theorem KernelChart.item4_sineSlopeColorMass_le_of_coeff {D : KernelChart} {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (wa : Fin 2 × Fin 2) (z : ℂ) (h : D.sineInputSlopeComponent H R i u = some (wa, z))
    (κ b s radius B : ℝ) (hb : 0 < b) (hs : 0 < s) (hr : 0 ≤ radius)
    (hB : radius * ‖z‖ ≤ B) (n : ℕ) (c : Fin (n + 2) → Bool) :
    (∑ l : Fin (n + 2) → JetLeg, if jetKernelOneStepWordColorMask c l then
      sineBranchDegreeWeight b s (n + 2) * D.sineInputChargedSlice H R i u κ s radius l else 0) ≤
    ∑ l : Fin (n + 2) → JetLeg, if jetKernelOneStepWordColorMask c l then
      sineBranchDegreeWeight b s (n + 2) * (B * wickSineSlopeLabelSlice wa.1 1 l) else 0 := by
  apply Finset.sum_le_sum
  intro l _
  split_ifs with hl
  · apply mul_le_mul_of_nonneg_left _ (by unfold sineBranchDegreeWeight; positivity)
    simp only [KernelChart.sineInputChargedSlice, KernelChart.sineComponentLabelBudget, h,
      Option.isSome_some, ite_true, wickSineSlopeLabelSlice, norm_one]
    split_ifs <;> simpa only [mul_zero, mul_one] using (by first | exact hB | exact le_rfl)
  · exact le_rfl

end TiltedIsing.Impl.RG.Packet3
