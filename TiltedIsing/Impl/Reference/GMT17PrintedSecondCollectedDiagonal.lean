-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRootedProjection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # Collection of the same-colour quadratic child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private def diagonalChildWord (γ : Fin 4) (y : Position) : Fin 2 → Leg :=
  ![(0, γ), (y, γ)]

private theorem secondRemainderTermWord_zero_first (u : Fin 2 → Leg)
    (j : Fin (secondRemainderTermCount 0)) :
    secondRemainderTermWord 0 u j 0 = u 0 := by
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem diagonalChildWord_rooted (γ : Fin 4) (y : Position) :
    (rootedParentInput (d := 0) (diagonalChildWord γ y)).val = diagonalChildWord γ y := by
  funext i
  exact Prod.ext (sub_zero _) rfl

private theorem diagonalChildWord_phase (γ : Fin 4) (y : Position) :
    (∏ i : Fin 2, fermiPhase (diagonalChildWord γ y i).2 (diagonalChildWord γ y i).1) =
      fermiPhase γ y := by
  have h₀ : fermiPhase γ (0 : Position) = 1 := by simp [fermiPhase, positionCharacter]
  rw [Fin.prod_univ_two]
  change fermiPhase γ 0 * fermiPhase γ y = fermiPhase γ y
  rw [h₀, one_mul]

private abbrev DiagonalProjectionIndex (γ : Fin 4) (x y : Position) :=
  {j : Fin (secondRemainderTermCount 0) // secondRemainderTermWord 0 (diagonalChildWord γ y) j = diagonalChildWord γ x}

private theorem diagonalProjection_eq_field (γ : Fin 4) (x y : Position) :
    (∑' j : DiagonalProjectionIndex γ x y, secondRemainderTermWeight 0 (diagonalChildWord γ y) j.val) =
      planeFieldQuadraticRemainder 0 y γ (x, γ) := by
  classical
  let u := diagonalChildWord γ y
  let v := diagonalChildWord γ x
  have he (j : Fin 6) :
      secondRemainderTermWord 0 u j = v ↔ secondRemainderTermWord 0 u j 1 = (x, γ) := by
    refine ⟨fun h => congrFun h 1, fun h => ?_⟩
    funext i
    fin_cases i
    · exact secondRemainderTermWord_zero_first u j
    · exact h
  let S : Set (Fin (secondRemainderTermCount 0)) := {j | secondRemainderTermWord 0 u j = v}
  change (∑' j : S, secondRemainderTermWeight 0 u j.val) = _
  rw [tsum_subtype S (secondRemainderTermWeight 0 u), tsum_fintype]
  simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
  change (∑ j : Fin 6, if secondRemainderTermWord 0 u j = v then secondRemainderTermWeight 0 u j else 0) = _
  rw [Fin.sum_univ_succ]
  change (if secondRemainderTermWord 0 u (0 : Fin 6) = v then (1 : ℂ) else 0) +
    (∑ j : Fin 5, if secondRemainderTermWord 0 u j.succ = v then -secondStencilWeight u j else 0) = _
  simp only [he]
  have h₁ : (if secondRemainderTermWord 0 u (0 : Fin 6) 1 = (x, γ) then (1 : ℂ) else 0) =
      planeFieldAt (y, γ) (x, γ) := by
    change (if (y, γ) = (x, γ) then (1 : ℂ) else 0) = (Finsupp.single (y, γ) 1) (x, γ)
    rw [Finsupp.single_apply]
  have h₂ : (∑ j : Fin 5, if secondRemainderTermWord 0 u j.succ 1 = (x, γ)
      then -secondStencilWeight u j else 0) = -planeFieldJet 0 y γ (x, γ) := by
    have h := congrArg (fun F : PlaneField => F (x, γ)) (secondStencil_sum_field_eq u)
    change _ = planeFieldJet 0 y γ (x, γ) at h
    simp only [Finsupp.finsetSum_apply] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if secondStencilWord u j 1 = (x, γ) then -secondStencilWeight u j else 0) = _
    simp only [Finsupp.smul_apply, smul_eq_mul, planeFieldAt,
      Finsupp.single_apply]
    split_ifs <;> simp_all
  rw [h₁, h₂]
  rw [planeFieldQuadraticRemainder, Finsupp.sub_apply, sub_eq_add_neg]

/-- At its two same-colour slots, collecting the resolved inherited
preparation gives the point preparation, including the kinetic stencil.
The rooted fibre keeps the original displacement until the kinetic
projection has been summed. This is the quadratic part of GMT17 (6.10)
and (6.46), pp. 48 and 53. -/
theorem secondCompleteProjectedKernel_diagonal_eq_prepared :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ,
      ‖(z : ℂ)‖ ≤ 1 / 2 → (z : ℂ) = planeRatio (secondIncomingPoint a) →
      ∀ (γ : Fin 4) (x : Position),
        secondCompleteProjectedKernel a w z 0 ![(0, γ), (x, γ)] =
          planePrepared (secondIncomingPoint a) 0 ![(0, γ), (x, γ)] := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompleteChildCoefficient_mass_finite
  obtain ⟨r₂, hr₂, H₂⟩ := secondIncomingPoint_readoutsSummable
  obtain ⟨r₃, hr₃, H₃⟩ := topRetainedPointCoefficient_hasSum
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a ha w z hz hZ γ x
  classical
  let v := diagonalChildWord γ x
  let orig (U : TopCanonicalPlacement 0) := (topContourPlacementDatum U.1.2 U.2).1
  let J (y : Position) := TopRetainedPlacement (rootedParentInput (d := 0) (diagonalChildWord γ y)) ×
    DiagonalProjectionIndex γ x y
  let I := {t : SecondInheritedRemainderIndex 0 // secondInheritedRemainderWord 0 t = v}
  let j₀ (t : I) : SecondCompletePointFiber 0 v :=
    ⟨(.inr (.inl t.val), 0), by
      funext i
      change ((secondInheritedRemainderWord 0 t.val i).1 + 0,
        (secondInheritedRemainderWord 0 t.val i).2) = v i
      rw [add_zero, Prod.eta, t.property]⟩
  have hj₀ : Function.Bijective j₀ := by
    refine ⟨fun _ _ h => ?_, ?_⟩
    · have h' := congrArg (fun p : SecondCompletePointFiber 0 v => p.val.1) h
      exact Subtype.ext (Sum.inl.inj (Sum.inr.inj h'))
    · rintro ⟨⟨b | t | l, p⟩, h⟩
      · exact Fin.elim0 b.1.1
      · have hp : p = 0 := by
          have h₀ := congrArg (fun u : Fin 2 → Leg => (u 0).1) h
          change (secondRemainderTermWord 0 (orig t.1).val t.2 0).1 + p = 0 at h₀
          have hfirst := congrArg Prod.fst (secondRemainderTermWord_zero_first (orig t.1).val t.2)
          exact ((congrArg (· + p) (hfirst.trans (orig t.1).property)).trans (zero_add p)).symm.trans h₀
        subst p
        refine ⟨⟨t, ?_⟩, Subtype.ext rfl⟩
        funext i
        simpa only [translateResolvedWord, secondCompleteChildWord, Sum.elim_inr, Sum.elim_inl,
          add_zero, Prod.eta] using congrFun h i
      · exact (Nat.zero_ne_one l.down).elim
  let E := Equiv.ofBijective j₀ hj₀
  have hshape (t : I) : (orig t.val.1).val = diagonalChildWord γ ((orig t.val.1).val 1).1 := by
    have hc (i : Fin 2) : ((orig t.val.1).val i).2 = γ := by
      have h := congrArg (fun u : Fin 2 → Leg => (u i).2) t.property
      change (secondRemainderTermWord 0 (orig t.val.1).val t.val.2 i).2 =
        (diagonalChildWord γ x i).2 at h
      rw [secondRemainderTermWord_color] at h
      fin_cases i <;> exact h
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (orig t.val.1).property (hc 0)
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      exact Prod.ext rfl (hc 1)
  let toJ (t : I) : Σ y, J y :=
    let y := ((orig t.val.1).val 1).1
    ⟨y, ⟨t.val.1, Subtype.ext ((hshape t).trans (diagonalChildWord_rooted γ y).symm)⟩,
      ⟨t.val.2, by
        have h := t.property
        change secondRemainderTermWord 0 (orig t.val.1).val t.val.2 = v at h
        exact (congrArg (fun u => secondRemainderTermWord 0 u t.val.2) (hshape t)).symm.trans h⟩⟩
  let fromJ (t : Σ y, J y) : I :=
    ⟨(t.2.1.val, t.2.2.val), by
      change secondRemainderTermWord 0 (orig t.2.1.val).val t.2.2.val = v
      rw [show orig t.2.1.val = rootedParentInput (d := 0) (diagonalChildWord γ t.1) from t.2.1.property,
        diagonalChildWord_rooted]
      exact t.2.2.property⟩
  have hL : Function.LeftInverse fromJ toJ := fun _ => Subtype.ext rfl
  have hinj : Function.Injective (fun t : Σ y, J y => (t.1, t.2.1.val, t.2.2.val)) := by
    rintro ⟨y, U, j⟩ ⟨y', U', j'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨hU, hj⟩ := Prod.mk.inj h
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hU) (Subtype.ext hj)))
  have hR : Function.RightInverse fromJ toJ := by
    rintro ⟨y, U, j⟩
    have hy : ((orig U.val).val 1).1 = y := by
      rw [show orig U.val = rootedParentInput (d := 0) (diagonalChildWord γ y) from U.property,
        diagonalChildWord_rooted]
      rfl
    apply hinj
    exact Prod.ext hy rfl
  let F : I ≃ Σ y, J y := ⟨toJ, fromJ, hL, hR⟩
  let coeff := secondCompletePointCoefficient a w z 0 v
  have hs : Summable coeff := by
    have ht : (∑' t, ‖coeff t‖ₑ) < ⊤ := by
      rw [show coeff = secondCompletePointCoefficient a w z 0 v from rfl,
        secondCompletePointCoefficient_mass_eq]
      exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt
        (H₁ a (ha.trans (min_le_left _ _)) w z hz 0)
    simpa only [toReal_enorm] using (ENNReal.summable_toReal ht.ne).of_norm
  let g (t : Σ y, J y) := coeff (E (F.symm t))
  have hg : Summable g := (hs.comp_injective E.injective).comp_injective F.symm.injective
  let P := secondIncomingPoint a
  have hT : PlaneTranslationInvariant P := by
    intro d u y
    exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a d u y)
      (planeFastContribution_top_translationInvariant a d u y)
  have hA : PlaneAlternating P := by
    intro d u σ
    simp only [P, secondIncomingPoint, Pi.add_apply, planeBare_top_alternating a d u σ,
      planeFastContribution_top_alternating a d u σ, mul_add]
  have hφ (y : Position) : fermiPhase γ y ≠ 0 := Complex.exp_ne_zero _
  have hsum := rootedDiagonalRemainder_hasSum_prepared hT hA
    (H₂ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _))) hZ γ x
  let C := (fermiPhase γ x)⁻¹
  have hcol (y : Position) : (∑' t : J y, g ⟨y, t⟩) =
      C * (rescaleEven z 0 * (fermiPhase γ y * P 0 (diagonalChildWord γ y) *
        planeFieldQuadraticRemainder 0 y γ (x, γ))) := by
    let T := topRetainedPointCoefficient a (d := 0) (diagonalChildWord γ y)
    have hTsum : (∑' u, T u) = P 0 (diagonalChildWord γ y) := by
      simpa only [P, secondIncomingPoint, Pi.add_apply, planeBare, zero_add] using
        (H₃ a ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)) 0
          (diagonalChildWord γ y)).tsum_eq
    let W (j : DiagonalProjectionIndex γ x y) :=
      secondRemainderTermWeight 0 (diagonalChildWord γ y) j.val
    have hterm (t : J y) : g ⟨y, t⟩ = C * rescaleEven z 0 * (fermiPhase γ y * T t.1) * W t.2 := by
      change secondCompletePointCoefficient a w z 0 v (j₀ (fromJ ⟨y, t⟩)) = _
      have ho : (orig t.1.val).val = diagonalChildWord γ y := by
        rw [show orig t.1.val = rootedParentInput (d := 0) (diagonalChildWord γ y) from t.1.property,
          diagonalChildWord_rooted]
      have hv : secondRemainderTermWord 0 (orig t.1.val).val t.2.val = v := by
        rw [ho]
        exact t.2.property
      have hTphase : T t.1 = (fermiPhase γ y)⁻¹ * topPlacedCoefficient a t.1.val := by
        change (∏ i : Fin 2,
          fermiPhase ((rootedParentInput (d := 0) (diagonalChildWord γ y)).val i).2
            ((rootedParentInput (d := 0) (diagonalChildWord γ y)).val i).1)⁻¹ *
              topPlacedCoefficient a t.1.val = _
        rw [diagonalChildWord_rooted, diagonalChildWord_phase]
      simp only [secondCompletePointCoefficient, j₀, fromJ, secondCompleteChildWord,
        secondCompleteChildCoefficient, Sum.elim_inr, Sum.elim_inl,
        secondInheritedRemainderWord, secondInheritedRemainderCoefficient]
      change (∏ i, fermiPhase (secondRemainderTermWord 0 (orig t.1.val).val t.2.val i).2
        (secondRemainderTermWord 0 (orig t.1.val).val t.2.val i).1)⁻¹ *
        (rescaleEven z 0 * (topPlacedCoefficient a t.1.val *
          secondRemainderTermWeight 0 (orig t.1.val).val t.2.val)) = _
      rw [hv, ho, hTphase]
      change (∏ i : Fin 2, fermiPhase (diagonalChildWord γ x i).2 (diagonalChildWord γ x i).1)⁻¹ *
        (rescaleEven z 0 * (topPlacedCoefficient a t.1.val * W t.2)) = _
      rw [diagonalChildWord_phase, mul_inv_cancel_left₀ (hφ y)]
      unfold C
      ring
    rw [tsum_congr hterm]
    have hpro : (∑' j, W j) = planeFieldQuadraticRemainder 0 y γ (x, γ) :=
      diagonalProjection_eq_field γ x y
    have hf : Summable (fun t : J y => C * rescaleEven z 0 * (fermiPhase γ y * T t.1) * W t.2) :=
      (hg.sigma_factor y).congr hterm
    rw [hf.tsum_prod' (fun u => hf.prod_factor u)]
    have he (u : TopRetainedPlacement (rootedParentInput (d := 0) (diagonalChildWord γ y))) :
        (∑' j, C * rescaleEven z 0 * (fermiPhase γ y * T u) * W j) =
          (C * rescaleEven z 0 * fermiPhase γ y * planeFieldQuadraticRemainder 0 y γ (x, γ)) * T u := by
      rw [tsum_mul_left, hpro]
      ring
    simp_rw [he]
    rw [tsum_mul_left, hTsum]
    ring
  change (∑' t, coeff t) = planePrepared P 0 v
  calc
    _ = ∑' t : Σ y, J y, g t := (E.tsum_eq coeff).symm.trans (F.symm.tsum_eq (coeff ∘ E)).symm
    _ = ∑' y, C * (rescaleEven z 0 * (fermiPhase γ y * P 0 (diagonalChildWord γ y) *
        planeFieldQuadraticRemainder 0 y γ (x, γ))) := by
      rw [hg.tsum_sigma]
      exact tsum_congr hcol
    _ = _ := (hsum.mul_left C).tsum_eq.trans (inv_mul_cancel_left₀ (hφ x) _)

end TiltedIsing.Impl.Reference.GMT17Printed
