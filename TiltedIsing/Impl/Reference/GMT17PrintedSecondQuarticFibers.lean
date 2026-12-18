-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPositiveChildFibers
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRootedProjection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPositiveChildFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBareOriginalMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedOriginal
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareReadout
import Mathlib.Tactic

/-! # Original and collapsed quartic child fibres -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Index of the collapsed word in degree four. -/
def secondCollapsedIndex : Fin (secondRemainderTermCount 1) := (1 : Fin 2)

private theorem secondQuarticIndex_ne_original (j : Fin (secondRemainderTermCount 1)) :
    (j ≠ secondInheritedOriginalIndex 1) ↔ j = secondCollapsedIndex := by
  change (j ≠ (0 : Fin 2)) ↔ j = (1 : Fin 2)
  exact ⟨Fin.eq_one_of_ne_zero j, fun h h₀ => (by decide : (1 : Fin 2) ≠ 0) (h.symm.trans h₀)⟩

/-- The collapsed bare contribution at a prescribed quartic word. -/
noncomputable def secondBareCollapsedQuartic (a z : ℝ) (v : Fin 4 → Leg) : ℂ :=
  ∑' t : {t : SecondBarePointFiber 1 v // t.val.1.2 = secondCollapsedIndex},
    secondBarePointCoefficient a z 1 v t.val

/-- The collapsed inherited contribution at a prescribed quartic word. -/
noncomputable def secondInheritedCollapsedQuartic (a z : ℝ) (v : Fin 4 → Leg) : ℂ :=
  ∑' t : {t : SecondInheritedPointFiber 1 v // t.val.1.2 = secondCollapsedIndex},
    secondInheritedPointCoefficient a z 1 v t.val

/-- The negative quartic projections and the positive local reinsertion. -/
noncomputable def secondQuarticCorrection (a w z : ℝ) (v : Fin 4 → Leg) : ℂ :=
  secondBareCollapsedQuartic a z v + secondInheritedCollapsedQuartic a z v +
    ∑' t, secondLocalPointCoefficient w 1 v t

private theorem secondQuartic_tsum_split {ι : Type} (f : ι → ℂ) (j : ι → Fin (secondRemainderTermCount 1))
    (hs : Summable f) :
    (∑' t, f t) = (∑' t : {t // j t = secondInheritedOriginalIndex 1}, f t.val) +
      (∑' t : {t // j t = secondCollapsedIndex}, f t.val) := by
  let S : Set ι := {t | j t = secondInheritedOriginalIndex 1}
  let E : (Sᶜ : Set ι) ≃ {t // j t = secondCollapsedIndex} :=
    Equiv.subtypeEquivRight (fun t => secondQuarticIndex_ne_original (j t))
  exact (hs.tsum_subtype_add_tsum_subtype_compl S).symm.trans
    (congrArg (_ + ·) ((E.tsum_eq (f ∘ Subtype.val))))

/-- The quartic correction comprises the two negative collapse slices
and the positive normalized local endpoint. -/
theorem secondCompleteProjectedKernel_quartic_split :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ v : Fin 4 → Leg, secondCompleteProjectedKernel a w z 1 v =
        rescaleEven z 1 * (secondOrderedBareKernel a 1 v + planeFastContribution 0 (planeBare a) 1 v) +
          secondQuarticCorrection a w z v := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompletePointCoefficient_summable
  obtain ⟨r₂, hr₂, H₂⟩ := secondInheritedOriginalFiber_hasSum
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z hz v => ?_⟩
  let f := secondCompletePointCoefficient a w z 1 v
  let E := (secondCompletePointFiber_split 1 v).symm
  have hs : Summable f := H₁ a (ha.trans (min_le_left _ _)) w z hz 1 v
  have hbare : Summable (secondBarePointCoefficient a z 1 v) :=
    (hs.comp_injective (E.injective.comp Sum.inl_injective)).congr
      (fun t => secondCompletePointCoefficient_split a w z 1 v (.inl t))
  have hfast : Summable (secondInheritedPointCoefficient a z 1 v) :=
    (hs.comp_injective (E.injective.comp (Sum.inr_injective.comp Sum.inl_injective))).congr
      (fun t => secondCompletePointCoefficient_split a w z 1 v (.inr (.inl t)))
  rw [secondCompleteProjectedKernel_eq_of_summable a w z 1 v hs,
    secondQuartic_tsum_split _ (fun t => t.val.1.2) hbare, secondInheritedProjectedKernel,
    secondQuartic_tsum_split _ (fun t => t.val.1.2) hfast,
    (secondBareOriginalFiber_hasSum a z 1 v).tsum_eq,
    (H₂ a (ha.trans (min_le_right _ _)) z 1 v).tsum_eq]
  unfold secondQuarticCorrection secondBareCollapsedQuartic secondInheritedCollapsedQuartic
  ring

private theorem secondQuarticCorrection_zero_of_nonlocal (a w z : ℝ) (v : Fin 4 → Leg)
    (h : ¬ ∀ i, (v i).1 = (v 0).1) : secondQuarticCorrection a w z v = 0 := by
  haveI hNoBareCollapse : IsEmpty {t : SecondBarePointFiber 1 v // t.val.1.2 = secondCollapsedIndex} := ⟨fun t => by
    apply h
    let u := secondBareCarryWord 1 t.val.val.1.1.1 t.val.val.1.1.2
    have he : translateResolvedWord (secondCollapsedWord u) t.val.val.2 = v := by
      have hp := t.val.property
      rw [show t.val.val.1 = (t.val.val.1.1, secondCollapsedIndex) from Prod.ext rfl t.property] at hp
      exact hp
    intro i
    have hi := congrArg Prod.fst (congrFun he i)
    have h₀ := congrArg Prod.fst (congrFun he 0)
    change (u 0).1 + t.val.val.2 = (v i).1 at hi
    change (u 0).1 + t.val.val.2 = (v 0).1 at h₀
    exact hi.symm.trans h₀⟩
  haveI hNoInheritedCollapse : IsEmpty {t : SecondInheritedPointFiber 1 v // t.val.1.2 = secondCollapsedIndex} := ⟨fun t => by
    apply h
    let U := t.val.val.1.1
    let u := (topContourPlacementDatum U.1.2 U.2).1.val
    have he : translateResolvedWord (secondCollapsedWord u) t.val.val.2 = v := by
      have hp := t.val.property
      rw [show t.val.val.1 = (U, secondCollapsedIndex) from Prod.ext rfl t.property] at hp
      exact hp
    intro i
    have hi := congrArg Prod.fst (congrFun he i)
    have h₀ := congrArg Prod.fst (congrFun he 0)
    change (u 0).1 + t.val.val.2 = (v i).1 at hi
    change (u 0).1 + t.val.val.2 = (v 0).1 at h₀
    exact hi.symm.trans h₀⟩
  haveI hNoLocalQuartic : IsEmpty (SecondLocalPointFiber 1 v) := ⟨fun ⟨⟨⟨rfl⟩, x⟩, hx⟩ => by
    apply h
    intro i
    have hi : 0 + x = (v i).1 := congrArg Prod.fst (congrFun hx i)
    have h₀ : 0 + x = (v 0).1 := congrArg Prod.fst (congrFun hx 0)
    exact hi.symm.trans h₀⟩
  simp only [secondQuarticCorrection, secondBareCollapsedQuartic, secondInheritedCollapsedQuartic,
    tsum_empty, add_zero]

private def secondOnsiteQuartic (c : Fin 4 → Fin 4) : Fin 4 → Leg :=
  fun i => (0, c i)

private theorem secondBareCollapsedQuartic_onsite (a z : ℝ) (c : Fin 4 → Fin 4) :
    secondBareCollapsedQuartic a z (secondOnsiteQuartic c) =
      -rescaleEven z 1 * secondBareCarryCoefficient a 1 (0 : Fin 1) c := by
  let v := secondOnsiteQuartic c
  let t : {t : SecondBarePointFiber 1 v // t.val.1.2 = secondCollapsedIndex} :=
    ⟨⟨((((0 : Fin 1), c), secondCollapsedIndex), 0), by
      funext i
      exact Prod.ext rfl rfl⟩, rfl⟩
  have huniq (u : {t : SecondBarePointFiber 1 v // t.val.1.2 = secondCollapsedIndex}) : u = t := by
    have h := u.val.property
    rw [show u.val.val.1 = (u.val.val.1.1, secondCollapsedIndex) from Prod.ext rfl u.property] at h
    have hc (i : Fin 4) : u.val.val.1.1.2 i = c i := congrArg Prod.snd (congrFun h i)
    have hx : 0 + u.val.val.2 = 0 := congrArg Prod.fst (congrFun h 0)
    exact Subtype.ext (Subtype.ext (Prod.ext
      (Prod.ext (Prod.ext (Fin.eq_zero (u.val.val.1.1.1 : Fin 1)) (funext hc)) u.property) ((zero_add _).symm.trans hx)))
  unfold secondBareCollapsedQuartic
  rw [tsum_eq_single t (fun u hu => (hu (huniq u)).elim)]
  have hφ : (∏ i : Fin 4, fermiPhase (c i) (0 : Position)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [fermiPhase, positionCharacter]
  change (∏ i : Fin 4, fermiPhase (c i) (0 : Position))⁻¹ *
      (rescaleEven z 1 * (secondBareCarryCoefficient a 1 (0 : Fin 1) c * (-1))) = _
  rw [hφ, inv_one, one_mul]
  ring

private theorem secondLocalPointCoefficient_onsite (w : ℝ) (c : Fin 4 → Fin 4) :
    (∑' t, secondLocalPointCoefficient w 1 (secondOnsiteQuartic c) t) =
      if c = id then (w : ℂ) else 0 := by
  classical
  by_cases hc : c = id
  · subst c
    let t : SecondLocalPointFiber 1 (secondOnsiteQuartic id) := ⟨(⟨rfl⟩, 0), funext fun _ => Prod.ext (zero_add _) rfl⟩
    have huniq (u : SecondLocalPointFiber 1 (secondOnsiteQuartic id)) : u = t := by
      obtain ⟨⟨⟨_⟩, x⟩, hx⟩ := u
      have hpos : 0 + x = 0 := congrArg Prod.fst (congrFun hx 0)
      exact Subtype.ext (Prod.ext rfl ((zero_add x).symm.trans hpos))
    rw [ite_eq_left rfl, tsum_eq_single t (fun u hu => (hu (huniq u)).elim)]
    rfl
  · haveI : IsEmpty (SecondLocalPointFiber 1 (secondOnsiteQuartic c)) := ⟨fun ⟨⟨⟨_⟩, x⟩, hx⟩ =>
      hc (funext fun i => (congrArg Prod.snd (congrFun hx i)).symm)⟩
    rw [tsum_empty, ite_eq_right hc]

private theorem secondBareCollapsedQuartic_signed_sum (a z : ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      secondBareCollapsedQuartic a z (secondOnsiteQuartic σ)) =
        -rescaleEven z 1 * (bareCoordinate a : ℂ) := by
  classical
  simp only [secondBareCollapsedQuartic_onsite, mul_left_comm _ (-rescaleEven z 1), ← Finset.mul_sum]
  apply congrArg (-rescaleEven z 1 * ·)
  have hcarry (σ : Equiv.Perm (Fin 4)) :
      secondBareCarryCoefficient a 1 (0 : Fin 1) σ =
        (BareEndpoint.plaquette.activity a) *
          ∏ i, constantSiteVector (plaquetteOffset i) (σ i) := rfl
  simp only [hcarry, mul_left_comm _ (BareEndpoint.plaquette.activity a), ← Finset.mul_sum]
  let M := Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j
  change BareEndpoint.plaquette.activity a * (∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i)) = _
  have hdet : (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i)) = M.det := by
    rw [← Matrix.det_transpose M, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
  rw [hdet, show M.det = -16 from plane_plaquette_corner_det]
  simp only [BareEndpoint.activity, bareCoordinate]
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
