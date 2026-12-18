-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuadratic
public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticKineticRead
public import TiltedIsing.Impl.RG.RouteBReferenceNativeShellQuadratic
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Cancellation of the normalized quadratic Taylor contacts -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "QuadLabel" => (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)

/-- Exterior test of a single quadratic contact with ordered derivative slots. -/
@[expose] noncomputable def packet9RouteB_quadraticContactTest (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (l : QuadLabel) : ℂ :=
  ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
    ((if l.1 = α ∘ π then (1 : ℂ) else 0) *
      ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (μ (.inl (π k))) (nativePositionQuadraticContactDirs l.2 k))

private theorem groupedQuadratic_zero_off_degree
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (l : QuadLabel) (q : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut q.2.1 q.2.2).degree ≠ 2) :
    finiteWindowGroupedPlaneOrdinaryContact D z 1 j U (.inl l) q = 0 := by
  unfold finiteWindowGroupedPlaneOrdinaryContact nativePositionContactAmplitude
  exact dite_eq_right h

/-- Exchange the finite quadratic contact test with the signed cut
series, using the actual first moments and neutral exterior words. -/
theorem packet9RouteB_generatedQuadraticLocal_eq_of_cutSums
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U W : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (hμ : ∑ k, μ k = 0)
    (C : QuadLabel → ℂ) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A (q : Q) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2
    (∀ q, PlaneFlavourNeutral D (K q).colors ∨ A q = 0) →
    (∀ q k l, Integrable (fun x : Pos (K q).degree 0 => ‖x k - x l‖) (A q).variation) →
    (∀ l, HasSum (finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
      (.inl l)) (C l)) →
    HasSum (fun q : {q : Q // (K q).degree = 2} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverLocalAction D W Fin.elim0 α μ) →
    receiverLocalAction D W Fin.elim0 α μ = ∑ l, C l * packet9RouteB_quadraticContactTest D α μ l := by
  intro Q K A hNeutral hm hContact hRead
  let incl : {q : Q // (K q).degree = 2} → Q := Subtype.val
  have hSum (l : QuadLabel) : HasSum
      (fun q : {q : Q // (K q).degree = 2} =>
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U (.inl l) q.val)
      (C l) :=
    (Function.Injective.hasSum_iff (g := incl) Subtype.val_injective
      (fun q hq => groupedQuadratic_zero_off_degree D _ j U l q (fun hd => hq ⟨⟨q,hd⟩,rfl⟩))).mpr
      (hContact l)
  refine hRead.unique ((hasSum_sum (s := Finset.univ) (fun l _ => (hSum l).mul_right
    (packet9RouteB_quadraticContactTest D α μ l))).congr_fun ?_)
  intro q
  exact packet9RouteB_ordinaryCutLocal_eq_quadraticContacts D g j U q.val q.property α μ hμ
    (hNeutral q.val) (hm q.val)

/-- The signed kinetic subtraction cancels the quadratic local read
when the normalized generated contact coefficients agree with the
native kinetic coefficients. -/
theorem packet9RouteB_preparedQuadraticLocal_zero_of_nativeContacts
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (W : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane)
    (C : QuadLabel → ℂ)
    (hm : ∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖)
      (W 2 0 β Fin.elim0).variation)
    (hRaw : receiverLocalAction D W Fin.elim0 α μ = ∑ l, C l * packet9RouteB_quadraticContactTest D α μ l)
    (hC : ∀ l, (nativeDivisor D g j)⁻¹ * C l =
      nativePositionKineticContacts D g j 0 (.inl l)) :
    receiverLocalAction D (prepared D g j W) Fin.elim0 α μ = 0 := by
  let K := selectedP180KineticSubtraction D g j
  have hPrep : receiverLocalAction D (prepared D g j W) Fin.elim0 α μ =
      (nativeDivisor D g j)⁻¹ * receiverLocalAction D W Fin.elim0 α μ +
        receiverLocalAction D K Fin.elim0 α μ := by
    have hEval (β : ReceiverLegs 2) (q : Slots 2 0 → Plane) :=
      packet9RouteB_preparedReceiverLocal_eq D g j W β Fin.elim0 q (hm β)
    unfold receiverLocalAction receiverAlt
    simp_rw [hEval, Nat.reduceDiv, pow_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (fun a b : ℂ => a + b)
    · refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => ?_
      ring
    · rfl
  rw [hPrep, hRaw, packet9RouteB_kineticSubtractionLocal_eq_quadraticContacts, Finset.mul_sum]
  simp_rw [← mul_assoc, hC]
  simp only [packet9RouteB_quadraticContactTest, mul_assoc, add_neg_cancel]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
