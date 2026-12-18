-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBareOrderedAverage
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedOriginal
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import TiltedIsing.Impl.Reference.GMT17PrintedTopShape
import Mathlib.Tactic

/-! # The original ordered bare rows in the complete absolute fibre -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private def secondBareCarryOffset (d : ℕ) (e : Fin (secondBareEndpointCount d)) :
    Fin (2 * (d + 1)) → Position :=
  fun i => (secondBareCarryWord d e (fun _ => 0) i).1

private theorem secondBareCarryWord_eq (d : ℕ) (e : Fin (secondBareEndpointCount d))
    (c : Fin (2 * (d + 1)) → Fin 4) (i : Fin (2 * (d + 1))) :
    secondBareCarryWord d e c i = (secondBareCarryOffset d e i, c i) := by
  rcases d with _ | _ | d
  · exact Fin.elim0 e
  · rfl
  · rfl

private theorem secondOrderedBareKernel_eq_endpoint_sum (a : ℝ) (d : ℕ)
    (v : Fin (2 * (d + 1)) → Leg) :
    secondOrderedBareKernel a d v =
      ∑ e : Fin (secondBareEndpointCount d),
        (secondBareEndpoint d e).val.activity a *
          secondOrderedBareShape (n := 2 * d + 1) (secondBareCarryOffset d e) v := by
  classical
  rcases d with _ | _ | d
  · haveI hNoBareEndpoint : IsEmpty (Fin (secondBareEndpointCount 0)) := inferInstanceAs (IsEmpty (Fin 0))
    simp [secondOrderedBareKernel, planeTopBareShapeActivity]
  · simp only [secondOrderedBareKernel, Fintype.sum_bool, planeTopBareShapeActivity,
      ite_true, ite_false, Bool.false_eq_true, zero_mul, zero_add]
    conv_rhs =>
      change ∑ e : Fin 1, _
      rw [Fin.sum_univ_one]
    rw [BareEndpoint.activity_eq_native]
    rfl
  · simp only [secondOrderedBareKernel, Fintype.sum_bool]
    conv_rhs =>
      change ∑ e : Fin 2, _
      rw [Fin.sum_univ_two]
    rw [BareEndpoint.activity_eq_native, BareEndpoint.activity_eq_native, add_comm]
    rfl

private theorem secondBareOriginal_word (d : ℕ) (e : Fin (secondBareEndpointCount d))
    (c : Fin (2 * (d + 1)) → Fin 4) :
    secondBareRemainderWord d ((e, c), secondInheritedOriginalIndex d) =
      secondBareCarryWord d e c := by
  rcases d with _ | _ | d <;> rfl

private theorem secondBareOriginal_weight (a z : ℝ) (d : ℕ)
    (e : Fin (secondBareEndpointCount d)) (c : Fin (2 * (d + 1)) → Fin 4) :
    secondBareRemainderCoefficient a z d ((e, c), secondInheritedOriginalIndex d) =
      rescaleEven z d * secondBareCarryCoefficient a d e c := by
  rcases d with _ | _ | d <;>
    change rescaleEven z _ * (secondBareCarryCoefficient _ _ _ _ * 1) = _ <;> rw [mul_one]

/-- Translations of a resolved bare word with a prescribed output word. -/
abbrev SecondBarePointFiber (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :=
  {t : SecondBareRemainderIndex d × Position //
    translateResolvedWord (secondBareRemainderWord d t.1) t.2 = v}

/-- Phase-stripped coefficient of one member of the bare point fibre. -/
noncomputable def secondBarePointCoefficient (a z : ℝ) (d : ℕ)
    (v : Fin (2 * (d + 1)) → Leg) (t : SecondBarePointFiber d v) : ℂ :=
  (∏ i, fermiPhase (secondBareRemainderWord d t.val.1 i).2
    (secondBareRemainderWord d t.val.1 i).1)⁻¹ * secondBareRemainderCoefficient a z d t.val.1

private abbrev SecondBareMatchingEndpoint (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :=
  {e : Fin (secondBareEndpointCount d) //
    ∀ i, (v 0).1 - secondBareCarryOffset d e 0 + secondBareCarryOffset d e i = (v i).1}

private def secondBareOriginalFiber (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :
    SecondBareMatchingEndpoint d v ≃
      {t : SecondBarePointFiber d v // t.val.1.2 = secondInheritedOriginalIndex d} where
  toFun e :=
    ⟨⟨(((e.val, fun i => (v i).2), secondInheritedOriginalIndex d),
        (v 0).1 - secondBareCarryOffset d e.val 0), by
      rw [secondBareOriginal_word]
      funext i
      simp only [translateResolvedWord, secondBareCarryWord_eq]
      exact Prod.ext ((add_comm _ _).trans (e.property i)) rfl⟩, rfl⟩
  invFun t := ⟨t.val.val.1.1.1, by
    let e := t.val.val.1.1.1
    let c := t.val.val.1.1.2
    let x := t.val.val.2
    have ht (i : Fin (2 * (d + 1))) : (secondBareCarryOffset d e i + x, c i) = v i := by
      have h := t.val.property
      rw [show t.val.val.1 = ((e, c), secondInheritedOriginalIndex d) from Prod.ext rfl t.property,
        secondBareOriginal_word] at h
      simpa only [translateResolvedWord, secondBareCarryWord_eq] using congrFun h i
    have hx : x = (v 0).1 - secondBareCarryOffset d e 0 :=
      eq_sub_of_add_eq ((add_comm _ _).trans (congrArg Prod.fst (ht 0)))
    intro i
    rw [← hx, add_comm]
    exact congrArg Prod.fst (ht i)⟩
  left_inv _ := rfl
  right_inv t := by
    let e := t.val.val.1.1.1
    let c := t.val.val.1.1.2
    let x := t.val.val.2
    have ht (i : Fin (2 * (d + 1))) : (secondBareCarryOffset d e i + x, c i) = v i := by
      have h := t.val.property
      rw [show t.val.val.1 = ((e, c), secondInheritedOriginalIndex d) from Prod.ext rfl t.property,
        secondBareOriginal_word] at h
      simpa only [translateResolvedWord, secondBareCarryWord_eq] using congrFun h i
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Prod.ext (Prod.ext rfl (funext fun i => (congrArg Prod.snd (ht i)).symm))
      t.property.symm) (sub_eq_of_eq_add ((congrArg Prod.fst (ht 0)).symm.trans (add_comm _ _)))

/-- The original bare fibre sums to the rescaled coefficient in the
printed ordering, including the colour weights. -/
theorem secondBareOriginalFiber_hasSum (a z : ℝ) (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :
    HasSum (fun t : {t : SecondBarePointFiber d v // t.val.1.2 = secondInheritedOriginalIndex d} =>
      secondBarePointCoefficient a z d v t.val)
      (rescaleEven z d * secondOrderedBareKernel a d v) := by
  classical
  let E := secondBareOriginalFiber d v
  let S : Set (Fin (secondBareEndpointCount d)) := {e |
    ∀ i, (v 0).1 - secondBareCarryOffset d e 0 + secondBareCarryOffset d e i = (v i).1}
  let f (e : Fin (secondBareEndpointCount d)) :=
    rescaleEven z d * ((secondBareEndpoint d e).val.activity a * ∏ i, fermiPrefactor (v i).2)
  have he (e : S) : secondBarePointCoefficient a z d v (E e).val = f e.val := by
    let t : SecondBareRemainderIndex d := ((e.val, fun i => (v i).2), secondInheritedOriginalIndex d)
    change (∏ i, fermiPhase (secondBareRemainderWord d t i).2
      (secondBareRemainderWord d t i).1)⁻¹ * secondBareRemainderCoefficient a z d t = f e.val
    dsimp only [t]
    simp only [secondBareOriginal_word, secondBareOriginal_weight, secondBareCarryCoefficient,
      secondBareCarryWord_eq, Finset.prod_mul_distrib, f]
    have hφ : (∏ i, fermiPhase (v i).2 (secondBareCarryOffset d e.val i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
    calc
      _ = (∏ i, fermiPhase (v i).2 (secondBareCarryOffset d e.val i))⁻¹ *
          (∏ i, fermiPhase (v i).2 (secondBareCarryOffset d e.val i)) * f e.val := by unfold f; ring
      _ = _ := by rw [inv_mul_cancel₀ hφ, one_mul]
  have hsum : rescaleEven z d * secondOrderedBareKernel a d v = ∑' e : S, f e.val := by
    rw [secondOrderedBareKernel_eq_endpoint_sum, Finset.mul_sum, tsum_subtype S f, tsum_fintype]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : e ∈ S ↔ ∀ i : Fin (2 * d + 1 + 1),
        (v 0).1 - secondBareCarryOffset d e 0 + secondBareCarryOffset d e i = (v i).1 := Iff.rfl
    by_cases hm : e ∈ S
    · rw [Set.indicator_of_mem hm, secondOrderedBareShape, ite_eq_left (he.mp hm)]
      rfl
    · rw [Set.indicator_of_notMem hm, secondOrderedBareShape, ite_eq_right (mt he.mpr hm), mul_zero, mul_zero]
  rw [hsum]
  exact E.hasSum_iff.mp ((hasSum_fintype (fun e : S => f e.val)).summable.hasSum.congr_fun he)

/-- Include a bare point choice in the complete point fibre. -/
def secondBarePointInclusion (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :
    SecondBarePointFiber d v ↪ SecondCompletePointFiber d v where
  toFun t := ⟨(.inl t.val.1, t.val.2), t.property⟩
  inj' := by
    intro t u h
    exact Subtype.ext (Prod.ext (Sum.inl.inj (congrArg (fun s => s.val.1) h))
      (congrArg (fun s => s.val.2) h))

private theorem secondCompleteChildEnvelope_enorm_of_finite (a w z : ℝ) (d : ℕ)
    (v : Fin (2 * (d + 1)) → Leg)
    (h : (∑' t, ‖secondCompletePointCoefficient a w z d v t‖ₑ) < ⊤) :
    ‖secondCompleteChildEnvelope a w z d v‖ₑ =
      ∑' t, ‖secondCompletePointCoefficient a w z d v t‖ₑ := by
  rw [secondCompleteChildEnvelope, ← secondCompletePointCoefficient_mass_eq, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]

/-- The rescaled ordered bare coefficient is dominated by the existing
absolute fibre. Each matching bare endpoint uses projection index zero
and the unique translation determined by its first field. -/
theorem secondOrderedBareKernel_enorm_le_completeChildEnvelope :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
        ∀ (m : ℕ) (v : Fin (2 * (m + 1)) → Leg),
          ‖rescaleEven z m * secondOrderedBareKernel a m v‖ₑ ≤
            ‖secondCompleteChildEnvelope a w z m v‖ₑ := by
  classical
  obtain ⟨r, hr, H⟩ := secondCompleteChildCoefficient_mass_finite
  refine ⟨r, hr, fun a ha w z hz d v => ?_⟩
  let S := {t : SecondBarePointFiber d v // t.val.1.2 = secondInheritedOriginalIndex d}
  let E (t : S) := secondBarePointInclusion d v t.val
  have hE : Function.Injective E :=
    (secondBarePointInclusion d v).injective.comp Subtype.val_injective
  have hsum := (secondBareOriginalFiber_hasSum a z d v).tsum_eq
  have hfinite : (∑' t, ‖secondCompletePointCoefficient a w z d v t‖ₑ) < ⊤ := by
    rw [secondCompletePointCoefficient_mass_eq]
    exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt (H a ha w z hz d)
  rw [← hsum, secondCompleteChildEnvelope_enorm_of_finite a w z d v hfinite]
  exact enorm_tsum_le_tsum_enorm.trans
    (ENNReal.tsum_comp_le_tsum_of_injective hE (fun t =>
      ‖secondCompletePointCoefficient a w z d v t‖ₑ))

end TiltedIsing.Impl.Reference.GMT17Printed
