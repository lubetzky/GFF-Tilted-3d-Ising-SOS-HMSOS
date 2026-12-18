-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPositiveChildFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondActualPrefix
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondRootedProjection
import Mathlib.Tactic

/-! # The quartic collapse and reinsertion cancel in the signed child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private def secondQuarticDisplacementWord (c : Fin 4 → Fin 4)
    (x : Position × Position × Position) : Fin 4 → Leg :=
  fun i => (![0, x.1, x.2.1, x.2.2] i, c i)

private abbrev SecondQuarticRetainedColor (c : Fin 4 → Fin 4) :=
  {U : TopCanonicalPlacement 1 //
    ∀ i, ((topContourPlacementDatum U.1.2 U.2).1.val i).2 = c i}

private def secondInheritedCollapseFiber (c : Fin 4 → Fin 4) :
    SecondQuarticRetainedColor c ≃
      {t : SecondInheritedPointFiber 1 (secondOnsiteQuartic c) // t.val.1.2 = secondCollapsedIndex} where
  toFun U := ⟨⟨((U.val, secondCollapsedIndex), 0), by
    let v := (topContourPlacementDatum U.val.1.2 U.val.2).1
    funext i
    change ((v.val 0).1 + 0, (v.val i).2) = (0, c i)
    exact Prod.ext ((add_zero _).trans v.property) (U.property i)⟩, rfl⟩
  invFun t := ⟨t.val.val.1.1, by
    let U := t.val.val.1.1
    let v := (topContourPlacementDatum U.1.2 U.2).1
    have h := t.val.property
    rw [show t.val.val.1 = (U, secondCollapsedIndex) from Prod.ext rfl t.property] at h
    exact fun i => congrArg Prod.snd (congrFun h i)⟩
  left_inv _ := rfl
  right_inv t := by
    let U := t.val.val.1.1
    let v := (topContourPlacementDatum U.1.2 U.2).1
    have h := t.val.property
    rw [show t.val.val.1 = (U, secondCollapsedIndex) from Prod.ext rfl t.property] at h
    have hx := congrArg Prod.fst (congrFun h 0)
    change (v.val 0).1 + t.val.val.2 = 0 at hx
    rw [v.property, zero_add] at hx
    exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl t.property.symm) hx.symm))

private def secondQuarticRetainedDisplacements (c : Fin 4 → Fin 4) :
    SecondQuarticRetainedColor c ≃
      Σ x : Position × Position × Position, TopRetainedPlacement
        (rootedParentInput (d := 1) (secondQuarticDisplacementWord c x)) where
  toFun U := by
    let v := (topContourPlacementDatum U.val.1.2 U.val.2).1
    let x := ((v.val 1).1, (v.val 2).1, (v.val 3).1)
    refine ⟨x, U.val, Subtype.ext ?_⟩
    have h₀ : (secondQuarticDisplacementWord c x 0).1 = 0 := rfl
    funext i
    change v.val i = ((secondQuarticDisplacementWord c x i).1 -
      (secondQuarticDisplacementWord c x 0).1, c i)
    rw [h₀, sub_zero]
    apply Prod.ext _ (U.property i)
    fin_cases i
    · exact v.property
    · rfl
    · rfl
    · rfl
  invFun X := ⟨X.2.val, fun i => congrArg Prod.snd (congrFun (congrArg Subtype.val X.2.property) i)⟩
  left_inv _ := rfl
  right_inv X := by
    let J := Σ x : Position × Position × Position, TopRetainedPlacement
      (rootedParentInput (d := 1) (secondQuarticDisplacementWord c x))
    let key (X : J) := (X.1, X.2.val)
    have hinj : Function.Injective key := by
      rintro ⟨x, U⟩ ⟨y, V⟩ h
      obtain ⟨rfl, hUV⟩ := Prod.mk.inj h
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hUV))
    apply hinj
    have h := X.2.property
    have hv : (rootedParentInput (d := 1) (secondQuarticDisplacementWord c X.1)).val =
        secondQuarticDisplacementWord c X.1 := by
      funext i
      exact Prod.ext (sub_zero _) rfl
    have h' := (congrArg Subtype.val h).trans hv
    exact Prod.ext (Prod.ext (congrArg (fun v : Fin 4 → Leg => (v 1).1) h')
      (Prod.ext (congrArg (fun v : Fin 4 → Leg => (v 2).1) h')
        (congrArg (fun v : Fin 4 → Leg => (v 3).1) h'))) rfl

private theorem secondInheritedCollapseFiber_coeff (a z : ℝ) (c : Fin 4 → Fin 4)
    (U : SecondQuarticRetainedColor c) :
    secondInheritedPointCoefficient a z 1 (secondOnsiteQuartic c)
        (secondInheritedCollapseFiber c U).val =
      -rescaleEven z 1 * topPlacedCoefficient a U.val := by
  let v := (topContourPlacementDatum U.val.1.2 U.val.2).1
  change (∏ i : Fin 4, fermiPhase (v.val i).2 (v.val 0).1)⁻¹ *
    (rescaleEven z 1 * (topPlacedCoefficient a U.val * (-1))) = _
  rw [v.property]
  have hφ : (∏ i : Fin 4, fermiPhase (v.val i).2 (0 : Position)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [fermiPhase, positionCharacter]
  rw [hφ, inv_one, one_mul]
  ring

private theorem secondInheritedCollapsedQuartic_onsite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ _w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ c : Fin 4 → Fin 4,
        HasSum (fun x : Position × Position × Position =>
          let v := secondQuarticDisplacementWord c x
          (-rescaleEven z 1) * ((∏ i, fermiPhase (v i).2 (v i).1) *
            planeFastContribution 0 (planeBare a) 1 v))
          (secondInheritedCollapsedQuartic a z (secondOnsiteQuartic c)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompletePointCoefficient_summable
  obtain ⟨r₂, hr₂, H₂⟩ := topRetainedPointCoefficient_hasSum
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z hz c => ?_⟩
  let E := (secondQuarticRetainedDisplacements c).symm.trans (secondInheritedCollapseFiber c)
  let f (t : {t : SecondInheritedPointFiber 1 (secondOnsiteQuartic c) // t.val.1.2 = secondCollapsedIndex}) :=
    secondInheritedPointCoefficient a z 1 (secondOnsiteQuartic c) t.val
  let I := (secondCompletePointFiber_split 1 (secondOnsiteQuartic c)).symm
  have hf : Summable f := ((H₁ a (ha.trans (min_le_left _ _)) w z hz 1 _).comp_injective
    (I.injective.comp (Sum.inr_injective.comp (Sum.inl_injective.comp Subtype.val_injective)))).congr
      (fun t => secondCompletePointCoefficient_split a w z 1 _ (.inr (.inl t.val)))
  have hg := E.summable_iff.mpr hf
  have hsum : HasSum (f ∘ E) (secondInheritedCollapsedQuartic a z (secondOnsiteQuartic c)) :=
    E.hasSum_iff.mpr hf.hasSum
  refine (hsum.sigma (fun x => (hg.sigma_factor x).hasSum)).congr_fun fun x => ?_
  let v := secondQuarticDisplacementWord c x
  have hv : (rootedParentInput (d := 1) v).val = v := by
    funext i
    exact Prod.ext (sub_zero _) rfl
  let Φ := ∏ i, fermiPhase (v i).2 (v i).1
  have hφ : Φ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  have he (t : TopRetainedPlacement (rootedParentInput (d := 1) v)) :
      (f ∘ E) ⟨x, t⟩ = (-rescaleEven z 1 * Φ) * topRetainedPointCoefficient a (d := 1) v t := by
    change secondInheritedPointCoefficient a z 1 (secondOnsiteQuartic c)
      (secondInheritedCollapseFiber c ((secondQuarticRetainedDisplacements c).symm ⟨x, t⟩)).val = _
    rw [secondInheritedCollapseFiber_coeff]
    change -rescaleEven z 1 * topPlacedCoefficient a t.val =
      (-rescaleEven z 1 * Φ) * ((∏ i, fermiPhase ((rootedParentInput (d := 1) v).val i).2
        ((rootedParentInput (d := 1) v).val i).1)⁻¹ * topPlacedCoefficient a t.val)
    rw [hv, mul_assoc (-rescaleEven z 1), mul_inv_cancel_left₀ hφ]
  rw [tsum_congr he, tsum_mul_left, (H₂ a (ha.trans (min_le_right _ _)) 1 v).tsum_eq]
  change -rescaleEven z 1 * (Φ * _) = _
  ring

private theorem secondInheritedCollapsedQuartic_signed_sum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ _w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        secondInheritedCollapsedQuartic a z (secondOnsiteQuartic σ)) =
          -rescaleEven z 1 * planeEll (planeFastContribution 0 (planeBare a)) := by
  classical
  obtain ⟨r, hr, H⟩ := secondInheritedCollapsedQuartic_onsite
  refine ⟨r, hr, fun a ha w z hz => ?_⟩
  let G := planeFastContribution 0 (planeBare a)
  let f (σ : Equiv.Perm (Fin 4)) (x : Position × Position × Position) :=
    let v := secondQuarticDisplacementWord σ x
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (-rescaleEven z 1 * ((∏ i, fermiPhase (v i).2 (v i).1) * G 1 v))
  have h (σ : Equiv.Perm (Fin 4)) := (H a ha w z hz σ).mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs (σ : Equiv.Perm (Fin 4)) : Summable (f σ) := (h σ).summable
  have he (x : Position × Position × Position) : (∑ σ, f σ x) =
      -rescaleEven z 1 * planeQuarticTerm G x := by
    rw [planeQuarticTerm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    change f σ x = -rescaleEven z 1 * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      G 1 (secondQuarticDisplacementWord σ x) *
        ∏ i, fermiPhase (σ i) ((secondQuarticDisplacementWord σ x i).1))
    have hc (i : Fin 4) : (secondQuarticDisplacementWord σ x i).2 = σ i := rfl
    simp only [f, hc]
    ring
  calc
    _ = ∑ σ, ∑' x, f σ x := Finset.sum_congr rfl fun σ _ => (h σ).tsum_eq.symm
    _ = ∑' x, ∑ σ, f σ x := (Summable.tsum_finsetSum (fun σ _ => hs σ)).symm
    _ = _ := by rw [tsum_congr he, tsum_mul_left]; rfl

private theorem secondQuarticCorrection_signed_sum_onsite_id :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        secondQuarticCorrection a w z (secondOnsiteQuartic σ)) = 0 := by
  classical
  obtain ⟨r₁, hr₁, H₁⟩ := secondInheritedCollapsedQuartic_signed_sum
  obtain ⟨r₂, hr₂, H₂⟩ := planeFastContribution_top_readoutsSummable
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z hz hZ hw => ?_⟩
  have hlocal : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑' t, secondLocalPointCoefficient w 1 (secondOnsiteQuartic σ) t) = w := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
    · simp only [secondLocalPointCoefficient_onsite, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul]
      exact ite_eq_left (show (⇑(1 : Equiv.Perm (Fin 4))) = id from rfl)
    · intro σ _ hn
      have hne : (σ : Fin 4 → Fin 4) ≠ id := fun h => hn (Equiv.ext fun i => congrFun h i)
      rw [secondLocalPointCoefficient_onsite, ite_eq_right hne, mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  simp only [secondQuarticCorrection, mul_add, Finset.sum_add_distrib, hlocal,
    secondBareCollapsedQuartic_signed_sum, H₁ a (ha.trans (min_le_left _ _)) w z hz]
  have htotal : rescaleEven z 1 * ((bareCoordinate a : ℂ) +
      planeEll (planeFastContribution 0 (planeBare a))) = w := by
    rw [hw, planeNormalizedQuartic, secondIncomingPoint_ell_of_summable (H₂ a (ha.trans (min_le_right _ _))),
      rescaleEven, Complex.ofReal_add, Complex.ofReal_one, hZ]
    ring
  linear_combination -htotal

private noncomputable def secondQuarticCorrectionColorSum (a w z : ℝ) (c : Fin 4 → Fin 4) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    secondQuarticCorrection a w z (secondOnsiteQuartic (c ∘ σ))

private theorem secondQuarticCorrectionColorSum_permute (a w z : ℝ)
    (c : Fin 4 → Fin 4) (τ : Equiv.Perm (Fin 4)) :
    secondQuarticCorrectionColorSum a w z (c ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * secondQuarticCorrectionColorSum a w z c := by
  classical
  unfold secondQuarticCorrectionColorSum
  rw [Finset.mul_sum]
  let E : Equiv.Perm (Equiv.Perm (Fin 4)) := Equiv.mulLeft τ
  apply Fintype.sum_equiv E
  intro σ
  have he : ((Equiv.Perm.sign (E σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    change ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) = _
    rw [map_mul]
    push_cast
    rfl
  rw [he]
  change _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (_ *
    secondQuarticCorrection a w z (secondOnsiteQuartic (c ∘ τ ∘ σ)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, Function.comp_assoc]

/-- At a rooted quartic word, the averaged collapsed bare and inherited
rows cancel the averaged local reinsertion. -/
theorem secondQuarticCorrection_signed_sum_zero :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ v : RootedTopWord 1,
        (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          secondQuarticCorrection a w z (rootedParentInput (d := 1) (v.val ∘ σ)).val) = 0 := by
  classical
  obtain ⟨r, hr, H⟩ := secondQuarticCorrection_signed_sum_onsite_id
  refine ⟨r, hr, fun a ha w z hz hZ hw v => ?_⟩
  let c (i : Fin 4) := (v.val i).2
  by_cases hv : ∀ i, (v.val i).1 = (v.val 0).1
  · have he (σ : Equiv.Perm (Fin 4)) :
        (rootedParentInput (d := 1) (v.val ∘ σ)).val = secondOnsiteQuartic (c ∘ σ) := by
      funext i
      change ((v.val (σ i)).1 - (v.val (σ 0)).1, c (σ i)) = _
      exact Prod.ext (sub_eq_zero.mpr ((hv (σ i)).trans (hv (σ 0)).symm)) rfl
    simp only [he]
    change secondQuarticCorrectionColorSum a w z c = 0
    by_cases hc : Function.Injective c
    · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective c hc.bijective_of_finite
      rw [show c = id ∘ σ from rfl, secondQuarticCorrectionColorSum_permute]
      exact mul_eq_zero_of_right _ (H a ha w z hz hZ hw)
    · exact alternatingColorWord_eq_zero_of_not_injective _
        (secondQuarticCorrectionColorSum_permute a w z) hc
  · apply Finset.sum_eq_zero
    intro σ _
    rw [secondQuarticCorrection_zero_of_nonlocal, mul_zero]
    intro h
    apply hv
    intro i
    have hi := h (σ.symm i)
    have h₀ := h (σ.symm 0)
    change (v.val (σ (σ.symm i))).1 - (v.val (σ 0)).1 =
      (v.val (σ 0)).1 - (v.val (σ 0)).1 at hi
    change (v.val (σ (σ.symm 0))).1 - (v.val (σ 0)).1 =
      (v.val (σ 0)).1 - (v.val (σ 0)).1 at h₀
    rw [σ.apply_symm_apply, sub_self] at hi h₀
    exact (sub_eq_zero.mp hi).trans (sub_eq_zero.mp h₀).symm

/-- The complete quartic child becomes the native prepared kernel
inside the signed relative parent test. -/
theorem secondCompleteProjectedKernel_signedAverage_quartic_eq_prepared :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ v : RootedTopWord 1,
        secondSignedChildAverage (secondCompleteProjectedKernel a w z) 1 v.val =
          planePrepared (secondIncomingPoint a) 1 v.val := by
  classical
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompleteProjectedKernel_quartic_split
  obtain ⟨r₂, hr₂, H₂⟩ := secondQuarticCorrection_signed_sum_zero
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z hz hZ hw v => ?_⟩
  rw [← secondSignedChildAverage_original_eq_prepared a z hZ 1 Nat.one_ne_zero v]
  simp only [secondSignedChildAverage, ite_eq_right Nat.one_ne_zero, secondOriginalChildKernel,
    H₁ a (ha.trans (min_le_left _ _)) w z hz, mul_add, Finset.sum_add_distrib,
    H₂ a (ha.trans (min_le_right _ _)) w z hz hZ hw v, add_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
