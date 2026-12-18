-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOrder
import Mathlib.Tactic.NormNum

/-! # The fast and absorbed Wick signs of the released binary bridge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Equiv Grassmann

/-- In native order the labels are the black bridge and self slots, the
white bridge and self slots, and the four ordered receivers. The first
fast block reads receiver zero, the white bridge, and receivers two
and three. The second block reads the fast self pair, the black bridge
and receiver one. All labels refer to occurrences. -/
@[expose] def uvReleasedBridgeFastOrder (quartic self : Perm (Fin 4)) (flip : Bool) :
    Perm (Fin 8) :=
  swap 0 1 * whiteTwoCompensatorBase * finSumFinEquiv.permCongr (quartic.sumCongr self) *
    (if flip then swap 0 4 * swap 1 5 * swap 2 6 * swap 3 7 else 1)

/-- The reference order of the two original primitive blocks places the
fast self-pair ahead of the black bridge and receiver one in the
second block. -/
theorem uvReleasedBridgeFastOrder_reference :
    (⇑(uvReleasedBridgeFastOrder 1 1 false) : Fin 8 → Fin 8) = ![4, 2, 6, 7, 1, 3, 0, 5] := by
  funext i
  fin_cases i <;> decide

private theorem releasedBridgeFastOrder_sign (quartic self : Perm (Fin 4)) (flip : Bool) :
    (uvReleasedBridgeFastOrder quartic self flip).sign = quartic.sign * self.sign := by
  have hbase : (swap 0 1 * whiteTwoCompensatorBase).sign = 1 := by
    norm_num [whiteTwoCompensatorBase, Equiv.Perm.sign_swap]
  have hflip : (if flip then swap (0 : Fin 8) 4 * swap 1 5 * swap 2 6 * swap 3 7 else 1).sign = 1 := by
    cases flip <;> norm_num [Equiv.Perm.sign_swap]
  unfold uvReleasedBridgeFastOrder
  rw [Equiv.Perm.sign_mul, hflip, mul_one, Equiv.Perm.sign_mul, hbase, one_mul,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem wickSign_of_order {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+t)) (σ : Perm (Fin (q+q+t)))
    (h : ((Finset.univ.sort (· ≤ ·)).map a.words).flatten = List.ofFn σ) :
    a.wickSign = (σ.sign : ℂ) * pairNormalization q := by
  have hperm : gaussianOccurrencePermutation _ a.partition = σ :=
    Equiv.ext (congrFun (List.ofFn_injective ((gaussianOccurrencePermutation_ofFn _ _).trans h)))
  rw [GaussianOccurrenceFamily.wickSign, hperm]

/-- With the bridge and self slots in selected-first order, the minus
sign of the reciprocal insertion changes the native Wick sign to the
product of the two original fast Wick signs. The primitive words may
use arbitrary within-owner orders, and exchanging the two even owners
does not change the result. The lower and exterior receiver signs
refer to the same canonical layout as the fast order. -/
theorem uvReleasedBridge_wickSign_of_primitiveWords
    (native : GaussianOccurrenceFamily (Fin 2) (2+2+4))
    (quartic : GaussianOccurrenceFamily (Fin 1) (0+0+4))
    (self : GaussianOccurrenceFamily (Fin 1) (1+1+2))
    (σ τ : Perm (Fin 4)) (flip : Bool)
    (hn : ((Finset.univ.sort (· ≤ ·)).map native.words).flatten =
      List.ofFn (uvReleasedBridgeFastOrder σ τ flip))
    (hq : quartic.words 0 = List.ofFn σ)
    (hs : self.words 0 = List.ofFn τ) :
    -native.wickSign = quartic.wickSign * self.wickSign := by
  rw [wickSign_of_order (q := 2) (t := 4) native _ hn,
    wickSign_of_order (q := 0) (t := 4) quartic σ (by simpa using hq),
    wickSign_of_order (q := 1) (t := 2) self τ (by simpa using hs),
    releasedBridgeFastOrder_sign]
  norm_num [pairNormalization, Units.val_mul, Int.cast_mul]

/-- The self-contracted child keeps its fast pair fixed when ordering
its two raw patch slots. -/
@[expose] def uvReleasedBridgeSelfRawOrder (κ : Perm (Fin 2)) : Perm (Fin 4) :=
  finSumFinEquiv.permCongr ((1 : Perm (Fin 2)).sumCongr κ)

/-- Recover the signed native coefficient from the two actual fast
occurrence words with their raw patch orderings. The patch signs
cancel the relabelling signs of the fast Wick factors. The original
minus from the reciprocal insertion enters once. -/
theorem uvReleasedBridge_wickSign_mul_patchSigns_of_primitiveWords
    (native : GaussianOccurrenceFamily (Fin 2) (2+2+4))
    (quartic : GaussianOccurrenceFamily (Fin 1) (0+0+4))
    (self : GaussianOccurrenceFamily (Fin 1) (1+1+2))
    (σ τ ρ : Perm (Fin 4)) (κ : Perm (Fin 2)) (flip : Bool)
    (hn : ((Finset.univ.sort (· ≤ ·)).map native.words).flatten =
      List.ofFn (uvReleasedBridgeFastOrder σ τ flip))
    (hq : quartic.words 0 = List.ofFn (ρ.symm * σ : Perm (Fin 4)))
    (hs : self.words 0 = List.ofFn ((uvReleasedBridgeSelfRawOrder κ).symm * τ : Perm (Fin 4))) :
    -native.wickSign =
      ((ρ.sign : ℂ) * quartic.wickSign) * ((κ.sign : ℂ) * self.wickSign) := by
  have hk : (uvReleasedBridgeSelfRawOrder κ).sign = κ.sign := by
    simp [uvReleasedBridgeSelfRawOrder, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hc (z t : ℤˣ) : (z : ℂ) * ((z⁻¹ * t : ℤˣ) : ℂ) = (t : ℂ) := by
    rw [Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Int.cast_one, one_mul]
  rw [wickSign_of_order (q := 2) (t := 4) native _ hn,
    wickSign_of_order (q := 0) (t := 4) quartic (ρ.symm * σ) (by simpa using hq),
    wickSign_of_order (q := 1) (t := 2) self ((uvReleasedBridgeSelfRawOrder κ).symm * τ) (by simpa using hs),
    releasedBridgeFastOrder_sign, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]
  rw [show (ρ.symm : Perm (Fin 4)) = ρ⁻¹ from rfl,
    show (uvReleasedBridgeSelfRawOrder κ).symm = (uvReleasedBridgeSelfRawOrder κ)⁻¹ from rfl,
    map_inv, map_inv, hk]
  rw [← mul_assoc (ρ.sign : ℂ), ← mul_assoc (κ.sign : ℂ), hc, hc]
  norm_num [pairNormalization, Units.val_mul, Int.cast_mul]

end TiltedIsing.Impl.RG.Packet3
