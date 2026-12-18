-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import all TiltedIsing.Impl.RG.RouteBReferencePreparedExterior
import all TiltedIsing.Impl.RG.RouteBReferenceExteriorLocalAtom

/-! # The signed kinetic subtraction in the ordinary local receiver -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem directions_zero (c : Bool × Bool) :
    selectedPlaneDirections (c, JetMultiIndex.zero) = [] := by
  simp [selectedPlaneDirections, JetMultiIndex.zero]

private theorem directions_unit (c : Bool × Bool) (a : Fin 2) :
    selectedPlaneDirections (c, JetMultiIndex.unit a) = [a] := by
  fin_cases a <;> simp [selectedPlaneDirections, JetMultiIndex.unit]

private theorem directions_injective (c : Bool × Bool) :
    Function.Injective (fun d : JetMultiIndex => selectedPlaneDirections (c,d)) := by
  intro d e h
  apply Subtype.ext
  funext a
  have hc := congrArg (List.count a) h
  fin_cases a <;> simpa [selectedPlaneDirections, List.count_replicate] using hc

private def kineticLegs (β : Fin 2 → Bool × Bool) (a : Fin 2) : ReceiverLegs 2 :=
  fun k => (β k, if k = 0 then JetMultiIndex.zero else JetMultiIndex.unit a)

private theorem eval_kineticLegs (β : Fin 2 → Bool × Bool) (a : Fin 2) (k : Fin 2) :
    selectedPlaneDirections (kineticLegs β a k) = nativePositionQuadraticContactDirs (some (1,a)) k := by
  fin_cases k <;> simp [kineticLegs, nativePositionQuadraticContactDirs, directions_zero, directions_unit]

private theorem kineticLegs_matches (γ : ReceiverLegs 2) (β : Fin 2 → Bool × Bool) (a : Fin 2) :
    γ = kineticLegs β a ↔
      (Prod.fst ∘ γ) = β ∧ selectedPlaneDirections (γ 0) = [] ∧ selectedPlaneDirections (γ 1) = [a] := by
  constructor
  · rintro rfl
    exact ⟨rfl, by simp [kineticLegs, directions_zero], by simp [kineticLegs, directions_unit]⟩
  · rintro ⟨hc,h0,h1⟩
    funext k
    apply Prod.ext (congrFun hc k)
    apply directions_injective (γ k).1
    fin_cases k
    · simpa [kineticLegs, directions_zero] using h0
    · simpa [kineticLegs, directions_unit] using h1

/-- At quadratic degree the local kinetic correction is the signed
exterior read of the native slope contacts, with the subtraction sign. -/
theorem packet9RouteB_kineticSubtractionLocal_eq_quadraticContacts
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) :
    receiverLocalAction D (selectedP180KineticSubtraction D g j) Fin.elim0 α μ =
      -(∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionKineticContacts D g j 0 (.inl q) *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          ((if q.1 = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (μ (.inl (π k))) (nativePositionQuadraticContactDirs q.2 k)))) := by
  classical
  let T (β : Fin 2 → Bool × Bool) (s : Option (Fin 2 × Fin 2)) :=
    nativePositionKineticContacts D g j 0 (.inl (β,s))
  let F (β : Fin 2 → Bool × Bool) (s : Option (Fin 2 × Fin 2)) (π : Equiv.Perm (Fin 2)) :=
    (if β = α ∘ π then (1 : ℂ) else 0) *
      ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (μ (.inl (π k))) (nativePositionQuadraticContactDirs s k)
  have hT (β : Fin 2 → Bool × Bool) (a : Fin 2) :
      (if β = nativePositionLocalPairColors (β 0).1 then
        nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1 a) else 0) =
        T β (some (1,a)) := by
    by_cases hb : β = nativePositionLocalPairColors (β 0).1
    · rw [ite_eq_left hb]
      exact congrArg (nativePositionKineticContacts D g j 0)
        (show nativePositionKineticLabel (β 0).1 a = .inl (β,some (1,a)) by
          exact congrArg (fun β => (Sum.inl (β,some (1,a)) : NativePositionLocalLabel 0)) hb.symm)
    · simp [T, nativePositionKineticContacts, hb]
  have hLocal (γ : ReceiverLegs 2) (p : Slots 2 0 → Plane) :
      receiverLocal D (selectedPlaneDirections ∘ γ)
        (selectedP180KineticSubtraction D g j 2 0 γ Fin.elim0) p =
      -(∑ a : Fin 2, if γ = kineticLegs (Prod.fst ∘ γ) a then
        T (Prod.fst ∘ γ) (some (1,a)) *
          ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
            (p (.inl k)) (selectedPlaneDirections (γ k))
        else 0) := by
    rw [← kinetic_receiverLeaf_eq_local D g j γ Fin.elim0 p]
    let B := ∑ a : Fin 2, if (Prod.fst ∘ γ) = nativePositionLocalPairColors (γ 0).1.1 ∧
        selectedPlaneDirections (γ 0) = [] ∧ selectedPlaneDirections (γ 1) = [a] then
      nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (γ 0).1.1 a) else 0
    have hK : selectedP180KineticSubtraction D g j 2 0 γ Fin.elim0 =
        VectorMeasure.dirac (0 : Pos 2 0) (-B) := by
      simp only [B, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub]
      change -VectorMeasure.dirac (0 : Pos 2 0) B = VectorMeasure.dirac 0 (-B)
      ext E hE
      by_cases h0 : (0 : Pos 2 0) ∈ E
      · simp [VectorMeasure.dirac_apply_of_mem hE h0]
      · simp [VectorMeasure.dirac_apply_of_notMem h0]
    rw [hK, receiverLeaf_dirac_mul]
    rw [mul_neg]
    unfold B
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [kineticLegs_matches]
    by_cases h : selectedPlaneDirections (γ 0) = [] ∧ selectedPlaneDirections (γ 1) = [a]
    · simp only [h.1, h.2, and_true, eq_self, ite_true]
      exact (congrArg (fun c : ℂ => _ * c) (hT (Prod.fst ∘ γ) a)).trans (mul_comm _ _)
    · have hc : ¬ ((Prod.fst ∘ γ) = nativePositionLocalPairColors (γ 0).1.1 ∧
          selectedPlaneDirections (γ 0) = [] ∧ selectedPlaneDirections (γ 1) = [a]) :=
        fun hAll => h hAll.2
      simp only [hc, ite_false, mul_zero]
      rw [ite_eq_right (fun hAll => h hAll.2)]
  have hAxis (π : Equiv.Perm (Fin 2)) (a : Fin 2) :
      (∑ γ : ReceiverLegs 2, (if (Prod.fst ∘ γ) = α ∘ π then (1 : ℂ) else 0) *
        (if γ = kineticLegs (Prod.fst ∘ γ) a then T (Prod.fst ∘ γ) (some (1,a)) *
          ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
            (μ (.inl (π k))) (selectedPlaneDirections (γ k)) else 0)) =
        T (α ∘ π) (some (1,a)) * F (α ∘ π) (some (1,a)) π := by
    let γ₀ := kineticLegs (α ∘ π) a
    rw [Finset.sum_eq_single γ₀]
    · have hc : Prod.fst ∘ γ₀ = α ∘ π := rfl
      simp only [hc, γ₀, F, ite_true, one_mul, eval_kineticLegs]
    · intro γ _ hn
      by_cases hγ : Prod.fst ∘ γ = α ∘ π
      · have hn' : γ ≠ kineticLegs (α ∘ π) a := hn
        simp [hγ, hn']
      · rw [ite_eq_right hγ, zero_mul]
    · simp
  have hLabels (π : Equiv.Perm (Fin 2)) :
      (∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2), T q.1 q.2 * F q.1 q.2 π) =
        ∑ a : Fin 2, T (α ∘ π) (some (1,a)) * F (α ∘ π) (some (1,a)) π := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (α ∘ π)]
    · rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hn : T (α ∘ π) none = 0 := rfl
      have hz (a : Fin 2) : T (α ∘ π) (some (0,a)) = 0 := by
        simp [T, nativePositionKineticContacts]
      simp [hn, hz]
    · intro β _ hβ
      simp [F, hβ]
    · simp
  change receiverAlt α μ _ = -(∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
    T q.1 q.2 * ∑ π, (π.sign : ℂ) * F q.1 q.2 π)
  have hSwap :
      (∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2), T q.1 q.2 *
        ∑ π, (π.sign : ℂ) * F q.1 q.2 π) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * ∑ q : (Fin 2 → Bool × Bool) ×
        Option (Fin 2 × Fin 2), T q.1 q.2 * F q.1 q.2 π := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hSwap, ← Finset.sum_neg_distrib]
  unfold receiverAlt
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [hLocal, mul_neg]
  rw [Finset.sum_neg_distrib, mul_neg]
  apply congrArg (fun z : ℂ => -((π.sign : ℂ) * z))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, hLabels]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa only [Function.comp_def, Equiv.sumCongr_apply, Sum.map_inl] using hAxis π a

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
