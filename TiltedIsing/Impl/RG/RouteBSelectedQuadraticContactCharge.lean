-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import all TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import TiltedIsing.Impl.Reference.PlaneDerivativeFactor

/-! # Charge reversal for the conserving quadratic kinetic contact -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At conserving momenta the signed prepared kinetic contact is unchanged
by reversing the two field charges. Both the exterior permutation sign
and the linear momentum factor reverse. -/
theorem routeB_quadraticKineticContact_reverseCharge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) (hp : ∑ a, p a = 0) :
    receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0
      (fun i => ((α i).1, !(α i).2)) p =
    receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0 α p := by
  classical
  let sw := Equiv.swap (0 : Fin 2) 1
  let flip (x : Bool × Bool) := (x.1, !x.2)
  have hFlip (χ : Bool) (i : Fin 2) :
      flip (nativePositionLocalPairColors χ (sw i)) = nativePositionLocalPairColors χ i := by
    fin_cases i <;> rfl
  have hs : (sw.sign : ℂ) = -1 := by
    simp [sw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hMomentum (π : Equiv.Perm (Fin 2)) : p (.inl (π 0)) = -p (.inl (π 1)) := by
    have h := (Equiv.sum_comp (π.sumCongr (Equiv.refl (Fin 0))) p).trans hp
    simp only [Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, Fin.sum_univ_two,
      Equiv.sumCongr_apply, Sum.map_inl] at h
    exact eq_neg_of_add_eq_zero_left h
  change receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0 (flip ∘ α) p = _
  rw [kineticAlt, kineticAlt]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun π => ?_
  have hπ (i : Fin 2) : (Equiv.mulRight sw π) i = π (sw i) := rfl
  have hSign : ((Equiv.mulRight sw π).sign : ℂ) = -(π.sign : ℂ) := by
    change ((π * sw).sign : ℂ) = _
    rw [map_mul, Units.val_mul, Int.cast_mul, hs, mul_neg, mul_one]
  rw [hSign, neg_neg]
  have hSum : (∑ χ : Bool, ∑ a : Fin 2, if nativePositionLocalPairColors χ = α ∘ π then
      planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (p (.inl (π 1))) [a] *
        nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a) else 0) =
      -(∑ χ : Bool, ∑ a : Fin 2,
        if nativePositionLocalPairColors χ = (flip ∘ α) ∘ Equiv.mulRight sw π then
          planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (p (.inl (Equiv.mulRight sw π 1))) [a] *
            nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a) else 0) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a _ => ?_
    have hLabel : (nativePositionLocalPairColors χ = α ∘ π) ↔
        (nativePositionLocalPairColors χ = (flip ∘ α) ∘ Equiv.mulRight sw π) := by
      constructor <;> intro h <;> funext i
      · exact (hFlip χ i).symm.trans (congrArg flip (congrFun h (sw i)))
      · have hi := congrArg flip (congrFun h (sw i))
        have hinv : sw (sw i) = i := Equiv.swap_apply_self 0 1 i
        simpa only [hFlip, hπ, Function.comp_apply, hinv, flip, Bool.not_not, Prod.eta] using hi
    rw [hπ, show sw 1 = 0 by decide, hMomentum π]
    by_cases h : nativePositionLocalPairColors χ = α ∘ π
    · rw [ite_eq_left h, ite_eq_left (hLabel.mp h)]
      simp [planeDerivFactor, map_neg]
    · simp only [ite_eq_right h, ite_eq_right (mt hLabel.mpr h), neg_zero]
  rw [hSum, neg_mul_neg]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
