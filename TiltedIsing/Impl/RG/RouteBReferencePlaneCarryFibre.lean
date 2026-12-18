-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneReceiver
import TiltedIsing.Impl.RG.RouteBReferencePairlessReadout

/-! # The carry fibre of the signed plane receiver -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem receiverAction_signed_reorder
    (D : AdaptedInfraredCutoffData) {f m : ℕ} (B : SelectedPlaneWords)
    (col : Fin m → Fin 3) (γ : Fin f → Bool × Bool) (μ : Slots f m → Plane)
    (π : Equiv.Perm (Fin f)) :
    (π.sign : ℂ) * receiverAction D B col (γ ∘ π)
      (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) = receiverAction D B col γ μ := by
  simp only [receiverAction, receiverAlt, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  have hμ :
      (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) ∘ Equiv.sumCongr τ (Equiv.refl (Fin m)) =
        μ ∘ Equiv.sumCongr (π * τ) (Equiv.refl (Fin m)) := by
    funext k
    cases k <;> rfl
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hμ]
  change _ = ((π * τ).sign : ℂ) * _
  simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  rfl

/-- The zero-line unary fibre contributes exactly the incoming plane receiver.
The exterior alternation cancels the inverse field factorial of the carry. -/
theorem routeB_planeCarryFibre_eq_receiver
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    (he : Even f) (hf : 0 < f) (B : SelectedPlaneWords)
    (col : Fin m → Fin 3) (γ : Fin f → Bool × Bool) (μ : Slots f m → Plane) :
    (∑' d : {d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β //
      routeB_planeOccurrenceDegreeKey d.2 = none},
      ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
        if Prod.fst ∘ d.val.1 = γ ∘ π then
          routeB_retainedExteriorRead D g j d.val.2 B col
            (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
        else 0) =
      receiverAction D B col γ μ := by
  let I := {d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β //
    routeB_planeOccurrenceDegreeKey d.2 = none}
  let J (β : ReceiverLegs f) := {d : SelectedPlaneShape (m := m) β // d.q = 0 ∧ d.r = 0}
  have hKey (d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β) :
      routeB_planeOccurrenceDegreeKey d.2 = none ↔ d.2.q = 0 ∧ d.2.r = 0 := by
    unfold routeB_planeOccurrenceDegreeKey
    by_cases h : d.2.r = 0 ∧ d.2.q = 0
    · simp [h]
    · rw [ite_eq_right h]
      simp only [reduceCtorEq, false_iff]
      exact fun h' => h ⟨h'.2,h'.1⟩
  let E : I ≃ Σ β, J β :=
    ⟨fun d => ⟨d.val.1,d.val.2,(hKey d.val).mp d.property⟩,
      fun d => ⟨⟨d.1,d.2.val⟩,(hKey ⟨d.1,d.2.val⟩).mpr d.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let (β : ReceiverLegs f) : Fintype (J β) :=
    Fintype.ofEquiv _ (routeB_pairlessPlaneShapeEquiv β he hf)
  let : Fintype I := Fintype.ofEquiv _ E.symm
  let R (π : Equiv.Perm (Fin f)) (d : I) :=
    routeB_retainedExteriorRead D g j d.val.2 B col
      (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
  let colour (d : I) := Prod.fst ∘ d.val.1
  have hTerm (π : Equiv.Perm (Fin f)) :
      (∑ d : I, if colour d = γ ∘ π then R π d else 0) =
        (f.factorial : ℂ)⁻¹ * receiverAction D B col (γ ∘ π)
          (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) := by
    let β (δ : Fin f → JetMultiIndex) : ReceiverLegs f := fun l => (γ (π l), δ l)
    let L : (Σ δ, J (β δ)) ≃ {d : I // colour d = γ ∘ π} := by
      refine Equiv.ofBijective (fun x => ⟨E.symm ⟨β x.1,x.2⟩,rfl⟩) ⟨?_,?_⟩
      · intro x y h
        have hxy : (⟨β x.1,x.2⟩ : Σ b, J b) = ⟨β y.1,y.2⟩ :=
          E.symm.injective (congrArg Subtype.val h)
        have hδ : x.1 = y.1 := by
          funext l
          exact congrArg (fun p : Σ b, J b => (p.1 l).2) hxy
        rcases x with ⟨x,dx⟩
        rcases y with ⟨y,dy⟩
        dsimp at hδ
        subst y
        exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
      · rintro ⟨d,hd⟩
        rcases hd' : E d with ⟨b,k⟩
        have hb : b = β (Prod.snd ∘ b) := by
          funext l
          apply Prod.ext
          · exact (congrArg (fun p : Σ b, J b => (p.1 l).1) hd').symm.trans (congrFun hd l)
          · rfl
        refine ⟨⟨Prod.snd ∘ b,cast (congrArg J hb) k⟩,?_⟩
        apply Subtype.ext
        apply E.injective
        rw [Equiv.apply_symm_apply, hd']
        exact Sigma.ext hb.symm (cast_heq _ _)
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    rw [← Equiv.sum_comp L (fun d => R π d.val)]
    have h := routeB_pairlessPlaneCarry_hasSum D g j he hf (γ ∘ π) B col
      (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
    exact (hasSum_fintype (fun x : Σ δ, J (β δ) => R π (L x).val)).unique h
  change (∑' d : I, ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
    (if colour d = γ ∘ π then R π d else 0)) = _
  rw [tsum_fintype, Finset.sum_comm]
  simp only [← Finset.mul_sum, hTerm]
  have hsign (π : Equiv.Perm (Fin f)) :
      (π.sign : ℂ) * ((f.factorial : ℂ)⁻¹ * receiverAction D B col (γ ∘ π)
          (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))) =
        (f.factorial : ℂ)⁻¹ * receiverAction D B col γ μ := by
    rw [mul_left_comm, receiverAction_signed_reorder]
  simp only [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (f.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero f)
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
