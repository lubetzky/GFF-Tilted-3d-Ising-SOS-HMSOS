-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
import Mathlib.Tactic

/-! # Signed telescope of the projected one-source receiving transfer -/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Replacing a projected transfer history gives one signed summand for
each changed step, and one term for the difference of initial remainders.
The old history precedes each marked transfer, and the new history follows it. -/
theorem sourceRemainderEvolution_sub_apply (R S : ℕ → E →ₗ[ℂ] E)
    (birth j : ℕ) (X Y : E) :
    sourceRemainderEvolution R birth j X - sourceRemainderEvolution S birth j Y =
      sourceRemainderEvolution R birth j (X - Y) +
        ∑ h ∈ Ico birth j, sourceRemainderEvolution R (h + 1) j
          ((R h - S h) (sourceRemainderEvolution S birth h Y)) := by
  induction j with
  | zero =>
    simp [sourceRemainderEvolution]
  | succ j ih =>
    by_cases hj : birth ≤ j
    · have hsum :
          (∑ h ∈ Ico birth j, sourceRemainderEvolution R (h + 1) (j + 1)
            ((R h - S h) (sourceRemainderEvolution S birth h Y))) =
          R j (∑ h ∈ Ico birth j, sourceRemainderEvolution R (h + 1) j
            ((R h - S h) (sourceRemainderEvolution S birth h Y))) := by
        rw [map_sum]
        apply sum_congr rfl
        intro h hh
        have hle : h + 1 ≤ j := (mem_Ico.mp hh).2
        rw [sourceRemainderEvolution, ite_eq_left hle, LinearMap.comp_apply]
      rw [sum_Ico_succ_top hj, hsum, sourceRemainderEvolution_self, LinearMap.id_apply]
      simp only [sourceRemainderEvolution, ite_eq_left hj, LinearMap.comp_apply]
      have hsplit (a b : E) : R j a - S j b =
          R j (a - b) + (R j - S j) b := by
        simp only [map_sub, LinearMap.sub_apply]
        abel
      rw [hsplit, ih, map_add]
      abel
    · have hle : j + 1 ≤ birth := by omega
      simp [sourceRemainderEvolution, hj, Ico_eq_empty_of_le hle]

/-- The signed difference of two trimmed steps keeps the changed
transfer, changed receiving probe and changed local unit as separate marks. -/
theorem trimSourceTransfer_sub_apply
    (T U : ℕ → E →ₗ[ℂ] E) (read read' : ℕ → E →ₗ[ℂ] ℂ)
    (unit unit' : ℕ → E) (j : ℕ) (X : E) :
    (trimSourceTransfer T read unit j - trimSourceTransfer U read' unit' j) X =
      (trimSourceTransfer (T - U) read unit j) X +
        ((read' (j + 1) - read (j + 1)) (U j X)) • unit (j + 1) +
        (read' (j + 1) (U j X)) • (unit' (j + 1) - unit (j + 1)) := by
  simp only [trimSourceTransfer, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, map_sub, sub_smul, smul_sub]
  abel

/-- A changed initial remainder, an internal transfer mark, or a
receiving-probe mark accounts for the entire observed difference. -/
theorem sourceReceivingColumn_sub
    (R S : ℕ → E →ₗ[ℂ] E) (r s : E →ₗ[ℂ] ℂ) (birth j : ℕ) (X Y : E) :
    r (sourceRemainderEvolution R birth j X) - s (sourceRemainderEvolution S birth j Y) =
      (r - s) (sourceRemainderEvolution S birth j Y) +
        r (sourceRemainderEvolution R birth j (X - Y)) +
        ∑ h ∈ Ico birth j, r (sourceRemainderEvolution R (h + 1) j
          ((R h - S h) (sourceRemainderEvolution S birth h Y))) := by
  rw [← map_sum]
  rw [add_assoc, ← map_add, ← sourceRemainderEvolution_sub_apply]
  simp only [LinearMap.sub_apply, map_sub]
  abel

open TiltedIsing.Impl.RG

/-- On one native period the signed change in the initial column retains
the difference of the two calibrated and locally subtracted restarts.
Each remaining mark changes one projected transfer or the receiving readout. -/
theorem nativeInitialColumn_sub (D : AdaptedInfraredCutoffData)
    (z u : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    let R g := nativeReceivingRemainder D g w L
    let r g := (nativeOutgoingProbe D g w L (j + 1)).comp (nativeReceivingTransfer D g L j)
    let X g := nativeCalibratedInsertion D g w L 0 -
      nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0
    nativeInitialColumn D z w L j - nativeInitialColumn D u w L j =
      (r z - r u) (sourceRemainderEvolution (R u) 0 j (X u)) +
        r z (sourceRemainderEvolution (R z) 0 j (X z - X u)) +
        ∑ h ∈ range j, r z (sourceRemainderEvolution (R z) (h + 1) j
          ((R z h - R u h) (sourceRemainderEvolution (R u) 0 h (X u)))) := by
  dsimp only
  simpa only [nativeInitialColumn, Nat.Ico_zero_eq_range, LinearMap.comp_apply] using
    sourceReceivingColumn_sub
      (nativeReceivingRemainder D z w L) (nativeReceivingRemainder D u w L)
      ((nativeOutgoingProbe D z w L (j + 1)).comp (nativeReceivingTransfer D z L j))
      ((nativeOutgoingProbe D u w L (j + 1)).comp (nativeReceivingTransfer D u L j))
      0 j
      (nativeCalibratedInsertion D z w L 0 -
        nativeFiniteDensity D z w L 0 • nativeSourceUnit D z w L 0)
      (nativeCalibratedInsertion D u w L 0 -
        nativeFiniteDensity D u w L 0 • nativeSourceUnit D u w L 0)

/-- At positive lag the source is born as a projected unit insertion.
The difference keeps one changed birth, transfer, or receiving readout. -/
theorem nativeBirthColumn_sub_of_lt (D : AdaptedInfraredCutoffData)
    (z u : ℂ) (w : ℤˣ) (L : ℝ) {j t : ℕ} (ht : t < j) :
    let R g := nativeReceivingRemainder D g w L
    let r g := (nativeOutgoingProbe D g w L (j + 1)).comp (nativeReceivingTransfer D g L j)
    let X g := R g t (nativeSourceUnit D g w L t)
    nativeBirthColumn D z w L j t - nativeBirthColumn D u w L j t =
      (r z - r u) (sourceRemainderEvolution (R u) (t + 1) j (X u)) +
        r z (sourceRemainderEvolution (R z) (t + 1) j (X z - X u)) +
        ∑ h ∈ Ico (t + 1) j, r z (sourceRemainderEvolution (R z) (h + 1) j
          ((R z h - R u h) (sourceRemainderEvolution (R u) (t + 1) h (X u)))) := by
  dsimp only
  simpa only [nativeBirthColumn, ite_eq_right (Nat.ne_of_lt ht), LinearMap.comp_apply] using
    sourceReceivingColumn_sub
      (nativeReceivingRemainder D z w L) (nativeReceivingRemainder D u w L)
      ((nativeOutgoingProbe D z w L (j + 1)).comp (nativeReceivingTransfer D z L j))
      ((nativeOutgoingProbe D u w L (j + 1)).comp (nativeReceivingTransfer D u L j))
      (t + 1) j
      (nativeReceivingRemainder D z w L t (nativeSourceUnit D z w L t))
      (nativeReceivingRemainder D u w L t (nativeSourceUnit D u w L t))

/-- At zero lag the subtraction of the direct carry stays outside
the two marks on the receiving map and the local unit. -/
theorem nativeBirthColumn_sub_self (D : AdaptedInfraredCutoffData)
    (z u : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    let r g := (nativeOutgoingProbe D g w L (j + 1)).comp (nativeReceivingTransfer D g L j)
    let X g := nativeSourceUnit D g w L j
    nativeBirthColumn D z w L j j - nativeBirthColumn D u w L j j =
      (r z - r u) (X u) + r z (X z - X u) - (nativeCarry D j z - nativeCarry D j u) := by
  dsimp only
  simp [nativeBirthColumn, LinearMap.comp_apply] <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
