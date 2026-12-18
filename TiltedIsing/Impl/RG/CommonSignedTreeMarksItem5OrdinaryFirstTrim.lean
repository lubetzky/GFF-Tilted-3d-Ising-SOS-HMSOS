-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedStep

import Mathlib.Tactic

/-! # Fixed trim on the unchanged ordinary first shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- At the initial carry, a change of engineering scale costs at most
two in field degree at least two. The spatial scale is held fixed. -/
theorem mass_pretrim_le_twice (A : Item5OrdinaryRow → ENNReal) (κ b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 < s) :
    mass A κ b s (s / 2) ≤ 2 * mass A κ b s s := by
  unfold mass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : i.1 = 0
  · simp [hi]
  simp only [hi, ite_false, ← mul_assoc]
  refine mul_le_mul_left ?_ (A i)
  let d := (((i.1 + 1 : ℕ) : ℝ) / 2 - 2)
  have hd : -1 ≤ d := by
    have h : (2 : ℝ) ≤ (i.1 + 1 : ℕ) := by exact_mod_cast (show 2 ≤ i.1 + 1 by omega)
    dsimp only [d]
    linarith only [h]
  have hp : (s / 2) ^ d ≤ 2 * s ^ d := by
    rw [show s / 2 = (1 / 2 : ℝ) * s by ring, Real.mul_rpow (by norm_num) hs.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num) hd).trans_eq (by norm_num)
  have hJet : (s / 2) ^ jetWordOrder i.2.1 ≤ s ^ jetWordOrder i.2.1 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hs]) _
  let L := Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val))
  let fac := ((i.1 + 1).factorial : ENNReal)⁻¹
  let E (t : ℝ) := ENNReal.ofReal (b ^ (i.1 + 1) * t ^ d)
  let J (t : ℝ) := ENNReal.ofReal (t ^ jetWordOrder i.2.1 * L)
  change E (s / 2) * fac * J (s / 2) ≤ 2 * (E s * fac * J s)
  have hE : E (s / 2) ≤ 2 * E s := by
    unfold E
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hb _)).trans_eq (by ring)
  have hJ : J (s / 2) ≤ J s :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJet (Real.exp_nonneg _))
  calc
    _ ≤ (2 * E s) * fac * J s := mul_le_mul' (mul_le_mul_left hE _) hJ
    _ = _ := by ac_rfl

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

/-- The first-shell trim prices the initial ordinary carry and the
unchanged Wick rows on their original cutoff. The initial ratio and
the prescribed local carry are zero. -/
theorem addressRemainder_ordinary_first_le_of_wick {D : KernelChart}
    (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b CTrim : ℝ) (hb : 0 ≤ b) (hz : (X.history 0).2 = 0) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A := X.addressRemainder 0
    (∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 0 f) κ b t t ≤
        ENNReal.ofReal CTrim * Item5OrdinaryRow.mass f κ b s t) →
    Item5OrdinaryRow.mass (fun r => (X.addressRemainder 1 r.slot).cutoffMass F w) κ b t t ≤
      ENNReal.ofReal CTrim *
        (2 * Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F w) κ b s s +
          Item5OrdinaryRow.mass (fun r => (X.addressFieldRows 0 r.slot A).cutoffMass F w) κ b s t) := by
  intro s t w A hTrim
  let N (r : Item5OrdinaryRow) := (A r.slot).cutoffMass F w
  let W (r : Item5OrdinaryRow) := (X.addressFieldRows 0 r.slot A).cutoffMass F w
  have he (r : Item5OrdinaryRow) :
      (X.addressField 0 r.slot A).cutoffMass F w = N r + W r := by
    have h := X.addressField_ordinary_cutoffMass_eq 0 F τ keep hz r
    dsimp only at h
    rw [h, Item5AddressFamily.cutoffMass_scale, hz]
    simp only [ordinaryLocalCarryMass, true_or, ite_true, add_zero, inv_one, one_pow,
      enorm_one, one_mul, zero_add]
    rfl
  have hp (r : Item5OrdinaryRow) :
      (X.addressRemainder 1 r.slot).cutoffMass F w =
        Item5OrdinaryTrimAddress.probeMass D F.1 0 (fun r => N r + W r) r := by
    rw [X.addressRemainder_succ_ordinary_cutoffMass 0 r F w, funext he]
  rw [funext hp]
  refine (hTrim (fun r => N r + W r)).trans ?_
  rw [Item5OrdinaryRow.mass_add]
  apply mul_le_mul_right
  refine add_le_add ?_ (le_refl (Item5OrdinaryRow.mass W κ b s t))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  change Item5OrdinaryRow.mass N κ b s t ≤ _
  rw [show t = s / 2 from infraredScale_succ D.shell 0]
  exact Item5OrdinaryRow.mass_pretrim_le_twice N κ b s hb hs

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
