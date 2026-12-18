-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBareOriginalMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSignedAverage
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # The positive-degree slices of the resolved child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- The local quartic part of the complete point fibre. -/
abbrev SecondLocalPointFiber (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :=
  {t : PLift (m = 1) × Position //
    translateResolvedWord (secondLocalChildWord m t.1) t.2 = v}

private def secondCompletePointFiber_split (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
    SecondCompletePointFiber m v ≃
      SecondBarePointFiber m v ⊕ (SecondInheritedPointFiber m v ⊕ SecondLocalPointFiber m v) :=
  let E := (Equiv.sumProdDistrib (SecondBareRemainderIndex m)
    (SecondInheritedRemainderIndex m ⊕ PLift (m = 1)) Position).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _))
  let P : ((SecondBareRemainderIndex m × Position) ⊕
      ((SecondInheritedRemainderIndex m × Position) ⊕ (PLift (m = 1) × Position))) → Prop :=
    Sum.elim (fun t => translateResolvedWord (secondBareRemainderWord m t.1) t.2 = v)
      (Sum.elim (fun t => translateResolvedWord (secondInheritedRemainderWord m t.1) t.2 = v)
        (fun t => translateResolvedWord (secondLocalChildWord m t.1) t.2 = v))
  (E.subtypeEquiv (p := fun t => translateResolvedWord (secondCompleteChildWord m t.1) t.2 = v)
      (q := P) (fun t => by rcases t with ⟨b | f | l, x⟩ <;> rfl)).trans
    (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum))

/-- Phase-stripped coefficient of a local point word. Its four fields
start at zero, so its coefficient is exactly the normalized quartic. -/
noncomputable def secondLocalPointCoefficient (w : ℝ) (m : ℕ)
    (v : Fin (2 * (m + 1)) → Leg) (_t : SecondLocalPointFiber m v) : ℂ :=
  (w : ℂ)

private theorem secondCompletePointCoefficient_split (a w z : ℝ) (m : ℕ)
    (v : Fin (2 * (m + 1)) → Leg)
    (t : SecondBarePointFiber m v ⊕ (SecondInheritedPointFiber m v ⊕ SecondLocalPointFiber m v)) :
    secondCompletePointCoefficient a w z m v ((secondCompletePointFiber_split m v).symm t) =
      Sum.elim (secondBarePointCoefficient a z m v)
        (Sum.elim (secondInheritedPointCoefficient a z m v) (secondLocalPointCoefficient w m v)) t := by
  rcases t with b | f | l
  · rfl
  · rfl
  · obtain ⟨⟨⟨rfl⟩, x⟩, hx⟩ := l
    change (∏ i : Fin 4, fermiPhase i (0 : Position))⁻¹ * (w : ℂ) = w
    rw [fermiPhase_product, inv_one, one_mul]

/-- The complete point fibre has finite absolute mass on the same small
ball as its uncollected coefficients. -/
theorem secondCompletePointCoefficient_summable :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ m v, Summable (secondCompletePointCoefficient a w z m v) := by
  obtain ⟨r, hr, H⟩ := secondCompleteChildCoefficient_mass_finite
  refine ⟨r, hr, fun a ha w z hz m v => ?_⟩
  have hfinite : (∑' t, ‖secondCompletePointCoefficient a w z m v t‖ₑ) < ⊤ := by
    rw [secondCompletePointCoefficient_mass_eq]
    exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt (H a ha w z hz m)
  simpa only [toReal_enorm] using (ENNReal.summable_toReal hfinite.ne).of_norm

/-- Separate the three signed slices after summing each point fibre. -/
theorem secondCompleteProjectedKernel_eq_of_summable (a w z : ℝ) (m : ℕ)
    (v : Fin (2 * (m + 1)) → Leg)
    (hs : Summable (secondCompletePointCoefficient a w z m v)) :
    secondCompleteProjectedKernel a w z m v =
      (∑' t, secondBarePointCoefficient a z m v t) +
        (secondInheritedProjectedKernel a z m v + ∑' t, secondLocalPointCoefficient w m v t) := by
  let E := (secondCompletePointFiber_split m v).symm
  let f := secondCompletePointCoefficient a w z m v
  let g := Sum.elim (secondBarePointCoefficient a z m v)
    (Sum.elim (secondInheritedPointCoefficient a z m v) (secondLocalPointCoefficient w m v))
  have he : f ∘ E = g := funext (secondCompletePointCoefficient_split a w z m v)
  have hg : Summable g := he ▸ E.summable_iff.mpr hs
  change (∑' t, f t) = _
  rw [← E.tsum_eq f, ← show (∑' t, (f ∘ E) t) = ∑' t, f (E t) from rfl, he]
  rw [(hg.comp_injective Sum.inl_injective).tsum_sum (hg.comp_injective Sum.inr_injective)]
  have hi := hg.comp_injective Sum.inr_injective
  rw [show (∑' t, g (.inr t)) =
      (∑' t, secondInheritedPointCoefficient a z m v t) + ∑' t, secondLocalPointCoefficient w m v t
      from (hi.comp_injective Sum.inl_injective).tsum_sum (hi.comp_injective Sum.inr_injective)]
  rfl

/-- At six fields and higher the bare and inherited fibres consist of
original rows only. The local endpoint is absent at these degrees. -/
theorem secondCompleteProjectedKernel_high_eq :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d (v : Fin (2 * (d + 2 + 1)) → Leg),
        secondCompleteProjectedKernel a w z (d + 2) v =
          rescaleEven z (d + 2) * (secondOrderedBareKernel a (d + 2) v +
            planeFastContribution 0 (planeBare a) (d + 2) v) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompletePointCoefficient_summable
  obtain ⟨r₂, hr₂, H₂⟩ := secondInheritedProjectedKernel_high_eq
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z hz d v => ?_⟩
  let E : SecondBarePointFiber (d + 2) v ≃
      {t : SecondBarePointFiber (d + 2) v // t.val.1.2 = secondInheritedOriginalIndex (d + 2)} :=
    ⟨fun t => ⟨t, Subsingleton.elim (α := Fin 1) t.val.1.2 (secondInheritedOriginalIndex (d + 2))⟩,
      Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  have hbare := (E.hasSum_iff.mpr (secondBareOriginalFiber_hasSum a z (d + 2) v)).tsum_eq
  change (∑' t, secondBarePointCoefficient a z (d + 2) v t) = _ at hbare
  haveI hNoLocalQuartic : IsEmpty (SecondLocalPointFiber (d + 2) v) := ⟨fun t => by have h := t.val.1.down; omega⟩
  rw [secondCompleteProjectedKernel_eq_of_summable a w z _ v
      (H₁ a (ha.trans (min_le_left _ _)) w z hz _ v),
    hbare, H₂ a (ha.trans (min_le_right _ _)) z d v, tsum_empty, add_zero, mul_add]

/-- The original rows before the quartic collapse or kinetic projection. -/
noncomputable def secondOriginalChildKernel (a z : ℝ) : PlaneKernel := fun m v =>
  rescaleEven z m * (secondOrderedBareKernel a m v + planeFastContribution 0 (planeBare a) m v)

/-- At positive degree the signed original rows recover the entire
native prepared kernel, with the incoming field rescaling. -/
theorem secondSignedChildAverage_original_eq_prepared (a z : ℝ)
    (hZ : (z : ℂ) = planeRatio (secondIncomingPoint a))
    (m : ℕ) (hm : m ≠ 0) (v : RootedTopWord m) :
    secondSignedChildAverage (secondOriginalChildKernel a z) m v.val =
      planePrepared (secondIncomingPoint a) m v.val := by
  classical
  let B := ((2 * (m + 1)).factorial : ℂ)
  let U := planeFastContribution 0 (planeBare a)
  have hroot (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
      (rootedParentInput (d := m) (v.val ∘ σ)).val =
        translateResolvedWord (v.val ∘ σ) (-(v.val (σ 0)).1) := by
    funext i
    exact Prod.ext (sub_eq_add_neg _ _) rfl
  have hbare (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
      secondOrderedBareKernel a m (rootedParentInput (d := m) (v.val ∘ σ)).val =
        secondOrderedBareKernel a m (v.val ∘ σ) := by
    rw [hroot]
    unfold secondOrderedBareKernel
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (planeTopBareShapeActivity (bareCoordinate a) m b * ·)
    unfold secondOrderedBareShape
    have h (i : Fin (2 * (m + 1))) :
        ((v.val (σ 0)).1 + -(v.val (σ 0)).1) - planeTopBareShapeOffset m b 0 +
          planeTopBareShapeOffset m b i = (v.val (σ i)).1 + -(v.val (σ 0)).1 ↔
        (v.val (σ 0)).1 - planeTopBareShapeOffset m b 0 +
          planeTopBareShapeOffset m b i = (v.val (σ i)).1 := by
      rw [← add_left_inj (a := (v.val (σ 0)).1)]
      constructor <;> intro hh <;> simpa only [add_assoc, add_comm, add_left_comm, sub_eq_add_neg,
        add_neg_cancel, add_zero, zero_add] using hh
    exact if_congr (forall_congr' h) rfl rfl
  have hfast (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
      U m (rootedParentInput (d := m) (v.val ∘ σ)).val =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * U m v.val := by
    rw [hroot]
    exact (planeFastContribution_top_translationInvariant a m (v.val ∘ σ) _).trans
      (planeFastContribution_top_alternating a m v.val σ)
  have hfac : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast Nat.factorial_ne_zero (2 * (m + 1))
  have havgFast : B⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * U m (rootedParentInput (d := m) (v.val ∘ σ)).val = U m v.val := by
    have ht (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * U m (rootedParentInput (d := m) (v.val ∘ σ)).val =
          U m v.val := by
      rw [hfast]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    change B⁻¹ * (B * _) = _
    rw [inv_mul_cancel_left₀ hfac]
  have havgBare : B⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondOrderedBareKernel a m
        (rootedParentInput (d := m) (v.val ∘ σ)).val = planeBare a m v.val := by
    simp only [hbare]
    exact (secondOrderedBareKernel_signed_average a m v.val).symm
  have hsplit :
      secondSignedChildAverage (secondOriginalChildKernel a z) m v.val =
        rescaleEven z m *
          ((B⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              secondOrderedBareKernel a m (rootedParentInput (d := m) (v.val ∘ σ)).val) +
           (B⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * U m (rootedParentInput (d := m) (v.val ∘ σ)).val)) := by
    rw [secondSignedChildAverage, ite_eq_right hm]
    simp only [secondOriginalChildKernel, B, U, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hsplit, havgBare, havgFast]
  cases m with
  | zero => exact (hm rfl).elim
  | succ m =>
    simp only [rescaleEven, Complex.ofReal_add, Complex.ofReal_one, hZ, planePrepared,
      secondIncomingPoint, Pi.add_apply, U, inv_pow]

/-- The signed average of every child of valence at least six is the
rescaled native preparation, using the same incoming ratio. -/
theorem secondCompleteProjectedKernel_signedAverage_high_eq_prepared :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      ∀ d (v : RootedTopWord (d + 2)),
        secondSignedChildAverage (secondCompleteProjectedKernel a w z) (d + 2) v.val =
          planePrepared (secondIncomingPoint a) (d + 2) v.val := by
  obtain ⟨r, hr, H⟩ := secondCompleteProjectedKernel_high_eq
  refine ⟨r, hr, fun a ha w z hz hZ d v => ?_⟩
  rw [← secondSignedChildAverage_original_eq_prepared a z hZ (d + 2) (by omega) v]
  have hm : d + 2 ≠ 0 := by omega
  simp only [secondSignedChildAverage, ite_eq_right hm, H a ha w z hz d, secondOriginalChildKernel]

end TiltedIsing.Impl.Reference.GMT17Printed
