-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryMobius
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor

/-! # Absolute interaction activities on revised block subfamilies -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s

/-- All nonempty subfamilies of the actual revised blocks, before enforcing
individual mark eligibility. Ineligible subfamilies have zero weight. -/
abbrev AuxiliaryLiftFirstInteractionSupport {T : InterfaceMatchingSector}
    (hS : AuxiliarySectorVerticalActive T) (Y : AuxiliaryInterfaceHistory T) :=
  ↥((auxiliaryLiftFirstNormalizedBlocks hS Y).powerset.erase ∅)

/-- A label with its required nonempty block subfamily. -/
abbrev AuxiliaryLiftFirstInteractionMark (hS : AuxiliarySectorVerticalActive S) :=
  AuxiliaryLiftFirstInteractionSupport hS X × U.family.Label (some s)

/-- The signed label activity multiplied by its block-subfamily Möbius coefficient. -/
def auxiliaryLiftFirstInteractionWeight {Y : AuxiliaryInterfaceHistory S}
    {hS : AuxiliarySectorVerticalActive S} (t : ℝ)
    (m : AuxiliaryLiftFirstInteractionMark U s Y hS) : ℝ :=
  auxiliaryLiftFirstNormalizedInteractionWeight U s t m.1.val m.2

private theorem liftFirstInteractionWeight_fiber_abs_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (t : ℝ) (ht : 4 * (C₀ : ℝ) * Real.log 3 ≤ t) (x : U.family.Label (some s)) :
    (∑' J : AuxiliaryLiftFirstInteractionSupport hS X, ENNReal.ofReal |auxiliaryLiftFirstInteractionWeight U s t (J, x)|) ≤
      if ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x then
        ENNReal.ofReal |U.family.coefficient (some s) x| *
          ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass (some s) x : ℝ) / 4))) else 0 := by
  let a := |contactActivity U.family t (some s) x|
  let d := fun J => Int.natAbs (interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s x) J)
  have heq : (∑' J : AuxiliaryLiftFirstInteractionSupport hS X,
      ENNReal.ofReal |auxiliaryLiftFirstInteractionWeight U s t (J, x)|) =
      ENNReal.ofReal a * ((∑ J ∈ (auxiliaryLiftFirstNormalizedBlocks hS X).powerset.erase ∅, d J : ℕ) : ℝ≥0∞) := by
    rw [tsum_fintype, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_coe_sort ((auxiliaryLiftFirstNormalizedBlocks hS X).powerset.erase ∅)
        (fun J => ENNReal.ofReal a * (d J : ℝ≥0∞))]
    apply Finset.sum_congr rfl
    intro J _
    rw [auxiliaryLiftFirstInteractionWeight, auxiliaryLiftFirstNormalizedInteractionWeight, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs]
    change ENNReal.ofReal (a * (d J.1 : ℝ)) = _
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
  rw [heq]
  have hsum := auxiliaryLiftFirstBlockMobius_absSum_le U s hS X x
  by_cases hex : ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x
  · rw [ite_eq_left hex] at hsum ⊢
    refine (mul_le_mul' (le_refl (ENNReal.ofReal a)) (Nat.cast_le.mpr hsum)).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm : (0 : ℝ) ≤ (U.family.mass (some s) x : ℝ) := Nat.cast_nonneg _
    have hlog : (C₀ : ℝ) * Real.log 3 ≤ t / 4 := by linarith
    have hk : ((C₀ * U.family.mass (some s) x : ℕ) : ℝ) * Real.log 3 ≤
        t * (U.family.mass (some s) x : ℝ) / 4 := by
      push_cast
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hlog)]
    have h := interface_activity_mul_pow_le U.family t (some s) x
      (C₀ * U.family.mass (some s) x) hk
    push_cast
    exact h
  · rw [ite_eq_right hex] at hsum ⊢
    have hzero : (∑ J ∈ (auxiliaryLiftFirstNormalizedBlocks hS X).powerset.erase ∅, d J) = 0 := Nat.eq_zero_of_le_zero hsum
    simp [hzero]

/-- The total absolute interaction activity of one actual history is charged to the changed
contact plaquettes. Its window bound is the activity rate times (2|W|+E). -/
theorem auxiliaryLiftFirstInteractionWeight_abs_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (t : ℝ) (ht : U.threshold ≤ t) (ht₃ : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (W : Finset (CylOrientedFace (auxiliaryPeriodMap S)))
    (hW : X.history.LiftFirstExpandedFootprintsIn (W : Set _)) :
    (∑' m : AuxiliaryLiftFirstInteractionMark U s X hS, ENNReal.ofReal |auxiliaryLiftFirstInteractionWeight U s t m|) ≤
      ENNReal.ofReal ((2 * (W.card : ℝ) + X.history.excess) *
        (U.normC * Real.exp (-U.normc * t))) := by
  let D := auxiliaryHistoryContactChange U s X
  let f := fun m : AuxiliaryLiftFirstInteractionMark U s X hS =>
    ENNReal.ofReal |auxiliaryLiftFirstInteractionWeight U s t m|
  change (∑' m, f m) ≤ _
  rw [← (Equiv.prodComm (U.family.Label (some s)) (AuxiliaryLiftFirstInteractionSupport hS X)).tsum_eq f]
  change (∑' m : U.family.Label (some s) × AuxiliaryLiftFirstInteractionSupport hS X, f (m.2, m.1)) ≤ _
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum (liftFirstInteractionWeight_fiber_abs_le U s X hS t ht₃)).trans ?_
  refine (interfaceAnchoredLabelSum_le U t ht (some s) D).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (auxiliaryLiftFirstHistoryContactChange_card_le U s X hS W hW)
    (mul_nonneg U.normC_pos.le (Real.exp_nonneg _))

end
end TiltedIsing.Impl.Interface
