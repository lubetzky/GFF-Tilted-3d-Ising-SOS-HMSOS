-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryWickStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
import Mathlib.Tactic

/-! # Ordinary carry at a chronological primitive birth -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

private theorem weight_halve_carry (r : Item5OrdinaryRow) {κ b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 < s) :
    r.weight κ b s (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (((r.1 + 1) / 2 : ℕ) : ℝ))) * r.weight κ b s s := by
  let k : ℕ := (r.1 + 1) / 2
  let d : ℝ := ((r.1 + 1 : ℕ) : ℝ) / 2 - 2
  have hk : (k : ℝ) * 2 ≤ (r.1 + 1 : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (r.1 + 1) 2
  have hd : -d ≤ 2 - (k : ℝ) := by dsimp [d]; linarith
  have hp : (s / 2) ^ d ≤ (2 : ℝ) ^ (2 - (k : ℝ)) * s ^ d := by
    rw [Real.div_rpow hs.le (by norm_num), div_eq_inv_mul, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd) (Real.rpow_nonneg hs.le _)
  have hj : (s / 2) ^ jetWordOrder r.2.1 ≤ s ^ jetWordOrder r.2.1 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold weight
  let B := b ^ (r.1 + 1)
  let L := Real.exp (κ * wickSpatialLength (wickSpatialSites s r.2.2.val))
  let F := ((r.1 + 1).factorial : ENNReal)⁻¹
  let C : ℝ := (2 : ℝ) ^ (2 - (k : ℝ))
  change ENNReal.ofReal (B * (s / 2) ^ d) * F *
    ENNReal.ofReal ((s / 2) ^ jetWordOrder r.2.1 * L) ≤
    ENNReal.ofReal C * (ENNReal.ofReal (B * s ^ d) * F * ENNReal.ofReal (s ^ jetWordOrder r.2.1 * L))
  have hB : 0 ≤ B := pow_nonneg hb _
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have he : ENNReal.ofReal (B * (C * s ^ d)) = ENNReal.ofReal C * ENNReal.ofReal (B * s ^ d) := by
    rw [← ENNReal.ofReal_mul hC]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (B * (C * s ^ d)) * F * ENNReal.ofReal (s ^ jetWordOrder r.2.1 * L) :=
      mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hp hB)) F)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hj (Real.exp_nonneg _)))
    _ = _ := by rw [he]; ac_rfl

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The ratio terms of the ordinary identity carry retain every tag and
segment of the old predecessor. -/
@[expose] noncomputable def ordinaryRatioBirthMass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (r : Item5OrdinaryRow) : ENNReal :=
  (∑ i : Fin ((r.1 + 1) / 2), ‖item5ProductMark
    (fun _ => (1 + (X.history j).2)⁻¹) (fun _ => (1 + (Y.history j).2)⁻¹) i‖ₑ) *
    (X.addressRemainder j r.slot).cutoffMass F w

/-- All marked inverse factors of the ordinary carry together cost
at most six times the ratio change. The degree-dependent count uses
the outgoing engineering scale with the original spatial scale. -/
theorem ordinaryRatioBirthMass_le_of_inverseBounds (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b : ℝ} (hb : 0 ≤ b)
    (hx : 1 + (X.history j).2 ≠ 0) (hy : 1 + (Y.history j).2 ≠ 0)
    (hix : ‖(1 + (X.history j).2)⁻¹‖ ≤ 4 / 3)
    (hiy : ‖(1 + (Y.history j).2)⁻¹‖ ≤ 4 / 3) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    Item5OrdinaryRow.mass (X.ordinaryRatioBirthMass Y j F w) κ b s t ≤
      ENNReal.ofReal (6 * ‖(Y.history j).2 - (X.history j).2‖) *
        Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F w) κ b s s := by
  intro s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [show t = s / 2 from infraredScale_succ D.shell j]
  let d := ‖(Y.history j).2 - (X.history j).2‖
  let B (r : Item5OrdinaryRow) := (X.addressRemainder j r.slot).cutoffMass F w
  rw [← Item5OrdinaryRow.mass_mul B]
  unfold Item5OrdinaryRow.mass
  apply ENNReal.tsum_le_tsum
  intro r
  by_cases hr : r.1 = 0
  · simp [hr]
  simp only [hr, ite_false]
  let k : ℕ := (r.1 + 1) / 2
  let C : ℝ := (2 : ℝ) ^ (2 - (k : ℝ))
  let P : ℝ := (4 / 3 : ℝ) ^ (k + 1) * d
  have hcoef (i : Fin k) :
      ‖item5ProductMark (fun _ => (1 + (X.history j).2)⁻¹)
        (fun _ => (1 + (Y.history j).2)⁻¹) i‖ₑ ≤ ENNReal.ofReal P := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [P, d, add_sub_add_left_eq_sub] using ratioCarry_single_le i hx hy hix hiy
  have hprice : ENNReal.ofReal C * ((k : ENNReal) * ENNReal.ofReal P) ≤ ENNReal.ofReal (6 * d) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    apply ENNReal.ofReal_le_ofReal
    have he : C * ((k : ℝ) * P) = ((16 / 3 : ℝ) * ((k : ℝ) * (2 / 3 : ℝ) ^ k)) * d := by
      unfold C P
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast,
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, pow_succ (4 / 3 : ℝ), div_eq_mul_inv, ← inv_pow]
      calc
        _ = (16 / 3 : ℝ) * ((k : ℝ) * ((2 : ℝ)⁻¹ ^ k * (4 / 3 : ℝ) ^ k)) * d := by ring
        _ = _ := by rw [← mul_pow, show (2 : ℝ)⁻¹ * (4 / 3) = 2 / 3 by norm_num]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith [ratioCarry_count_le k]) (norm_nonneg _)
  calc
    _ ≤ (ENNReal.ofReal C * r.weight κ b s s) * (((k : ENNReal) * ENNReal.ofReal P) * B r) := by
      apply mul_le_mul' (r.weight_halve_carry hb hs)
      unfold ordinaryRatioBirthMass
      apply mul_le_mul_left
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoef i)
    _ = (r.weight κ b s s) * ((ENNReal.ofReal C * ((k : ENNReal) * ENNReal.ofReal P)) * B r) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (mul_le_mul_left hprice _) _

/-- The changed prescribed local carries no untouched-endpoint tag. -/
@[expose] noncomputable def ordinaryLocalBirthMass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) : ENNReal :=
  let L := Item5CenteredState.localState D
  letI : Decidable (keep []) := Classical.propDecidable _
  if keep [] then
    ‖L.prepared (fun i : Fin (j + 1) => Y.history i.val) (Y.source j)
        [] (r.1 + 1) r.2.1 r.2.2.val -
      L.prepared (fun i : Fin (j + 1) => X.history i.val) (X.source j)
        [] (r.1 + 1) r.2.1 r.2.2.val‖ₑ
  else 0

/-- At the birth shell the ordinary field splits on its original address
family into the old-side ratio carry, the changed local, and the Wick
occurrences. All inherited carry coefficients at this shell are zero. -/
theorem addressFieldChange_ordinary_birth_cutoffMass (P Q : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    (X.addressFieldChange Y j r.slot old new marked).cutoffMass F w =
      (X.ordinaryRatioBirthMass Y j F w r + X.ordinaryLocalBirthMass Y j keep r) +
        (X.addressFieldMarks Y j r.slot old new marked).cutoffMass F w := by
  classical
  intro X Y w old new marked
  let H : Hist j := fun i => X.history i.val
  let K : Hist j := fun i => Y.history i.val
  have hzero : (marked r.slot).cutoffMass F w = 0 := by
    unfold Item5AddressFamily.cutoffMass
    apply Finset.sum_eq_zero
    intro i _
    rw [P.coefficient_addressRemainderChange_eq_zero_at_birth Q j r.slot i, enorm_zero, zero_mul]
  have hlocal (z : ℂ) :
      (Item5AddressFamily.single z).cutoffMass F w = if keep [] then ‖z‖ₑ else 0 := by
    by_cases hk : keep []
    all_goals
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w,
        Item5AddressFamily.allSegmentsWeight, hk]
  rw [addressFieldChange, Item5AddressFamily.cutoffMass_bind, Fintype.sum_bool, add_comm]
  change (Item5CarryMark.addressFamily H K (X.source j) (Y.source j) r.slot old marked).cutoffMass F w +
    _ = _
  rw [Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, Item5AddressFamily.cutoffMass_scale, hzero, mul_zero, zero_add,
    hlocal, ← Finset.sum_mul]
  rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
