-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
import Mathlib.Tactic

/-! # Retained permutations of the plane carry -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

@[expose] def routeB_pairlessSlots (f : ℕ) : Fin 0 ⊕ (Fin 0 ⊕ Fin f) ≃ Fin f :=
  (Equiv.emptySum _ _).trans (Equiv.emptySum _ _)

@[expose] def routeB_unarySlots (f : ℕ) : Fin f ≃ Σ _ : Fin 1, Fin f where
  toFun k := ⟨0,k⟩
  invFun k := k.2
  left_inv _ := rfl
  right_inv := by rintro ⟨v,k⟩; obtain rfl := Fin.eq_zero v; rfl

/-- The pairless occurrence of one child for a specified order of the retained slots.
The sources remain in the given order. -/
@[expose] abbrev routeB_pairlessPlaneShape
    {f m : ℕ} (β : Fin f → SelectedPlaneLeg) (he : Even f) (hf : 0 < f)
    (π : Equiv.Perm (Fin f)) : SelectedPlaneShape (m := m) β where
  r := 0
  fields := fun _ => f
  fields_even := fun _ => he
  fields_positive := fun _ => hf
  sources := fun _ => m
  legs := fun _ k => β (π.symm k)
  q := 0
  pick := ((routeB_pairlessSlots f).trans π).trans (routeB_unarySlots f)
  sourceSlots := routeB_unarySlots m
  sourceSlots_ordered := by
    intro v i k h
    exact h
  black := finZeroElim
  white := finZeroElim
  black_ordered := by intro i; exact i.elim0
  white_ordered := by intro i; exact i.elim0
  output := by
    intro k
    exact congrArg β (π.symm_apply_apply k)

/-- A plane occurrence with no covariance and one child is indexed by precisely
one retained permutation. Its source ordinals admit no further permutation. -/
@[expose] noncomputable def routeB_pairlessPlaneShapeEquiv
    {f m : ℕ} (β : Fin f → SelectedPlaneLeg) (he : Even f) (hf : 0 < f) :
    Equiv.Perm (Fin f) ≃ {a : SelectedPlaneShape (m := m) β // a.q = 0 ∧ a.r = 0} := by
  refine Equiv.ofBijective (fun π => ⟨routeB_pairlessPlaneShape β he hf π,rfl,rfl⟩) ⟨?_,?_⟩
  · intro π τ h
    ext k
    exact congrArg (fun a : SelectedPlaneShape (m := m) β =>
      (a.pick (.inr (.inr k))).2.val) (congrArg Subtype.val h)
  · rintro ⟨⟨r,F,hE,hF,S,legs,q,pick,sources,order,hb,hw,hbo,hwo,hout⟩,hq,hr⟩
    dsimp at hq hr
    subst q
    subst r
    have hField : F = fun _ => f := by
      have h := Fintype.card_congr pick
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
        Nat.zero_add] at h
      exact funext fun v => (congrArg F (Fin.eq_zero v)).trans h.symm
    have hSource : S = fun _ => m := by
      have h := Fintype.card_congr sources
      simp only [Fintype.card_fin, Fintype.card_sigma] at h
      exact funext fun v => (congrArg S (Fin.eq_zero v)).trans h.symm
    subst F
    subst S
    let π := ((routeB_pairlessSlots f).symm.trans pick).trans (routeB_unarySlots f).symm
    have hPick : ((routeB_pairlessSlots f).trans π).trans (routeB_unarySlots f) = pick := by
      apply Equiv.ext
      intro x
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hSources : sources = routeB_unarySlots m := by
      let e := (routeB_unarySlots m).trans sources.symm
      have hs : StrictMono e := order 0
      have he' : e = Equiv.refl _ := Equiv.ext fun k => hs.apply_eq
      apply Equiv.symm_bijective.injective
      exact Equiv.ext fun x => by
        have h := congrArg (fun p : Equiv.Perm (Fin m) => p ((routeB_unarySlots m).symm x)) he'
        simpa only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.refl_apply] using h
    have hLegs : legs = fun _ k => β (π.symm k) := by
      funext v k
      have hv : v = 0 := Fin.eq_zero v
      subst v
      have hh := hout (π.symm k)
      rw [← hPick] at hh
      change legs 0 (π (π.symm k)) = β (π.symm k) at hh
      simpa only [Equiv.apply_symm_apply] using hh
    refine ⟨π,Subtype.ext ?_⟩
    unfold routeB_pairlessPlaneShape
    simp only [hPick, hSources, hLegs]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
