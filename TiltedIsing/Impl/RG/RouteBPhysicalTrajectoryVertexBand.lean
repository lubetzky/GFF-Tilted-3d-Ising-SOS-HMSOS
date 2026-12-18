-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryFieldJetRow
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryStrongBand

/-! # The band clause at the source-free quadratic vertices of a shape

Every vertex of a shape of the leaf comparison at depth `j + 1` with no sources and two fields
satisfies the band clause at depth `j`, on routed lines with nonvanishing shell-`j` multipliers:
a vertex of a connected matching with at least two vertices has a contracted leg (crossing-line
argument), and the unique vertex of a shape with no lines has the exterior legs, which satisfy the
band clause at depth `j + 1` by assumption and hence at depth `j`. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The band clause is invariant under a reindexing of the legs. -/
theorem routeB_leafBandAdmissible_comp_equiv (D : AdaptedInfraredCutoffData) (j : ℕ) {a b : ℕ}
    (e : Fin a ≃ Fin b) (α : Fin b → Bool × Bool) (q : Fin b → ReferenceSamplingPlane)
    (h : RouteBLeafBandAdmissible D j α q) :
    RouteBLeafBandAdmissible D j (α ∘ e) (q ∘ e) := by
  intro hα
  have hα' : PlaneFlavourNeutral D α := by
    unfold PlaneFlavourNeutral at hα ⊢
    exact (Equiv.sum_comp e (fun y => referenceFlavorCharge (labelOfColour D (α y)))).symm.trans hα
  obtain ⟨b', u, hb, hq, hu, hs⟩ := h hα'
  refine ⟨b' ∘ e, u ∘ e, ?_, fun i => ?_, fun i => hu (e i), ?_⟩
  · rw [← hb]
    rfl
  · simpa [planeRetainedMomenta] using hq (e i)
  · have h1 : ∑ i, infraredPhysicalMomenta D.shell.p (b' ∘ e) (u ∘ e) i =
        ∑ i, infraredPhysicalMomenta D.shell.p b' u (e i) := rfl
    rw [h1, Equiv.sum_comp e (fun y => infraredPhysicalMomenta D.shell.p b' u y)]
    exact hs

/-- The band clause at a source-free quadratic vertex of a shape with retained legs `γ`. -/
theorem routeB_vertexBand
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (slot : Fin m ≃ Σ i, Fin (src i))
    (σ : Equiv.Perm (Fin q)) (p : Fin q → ReferenceSamplingPlane)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (χ : Fin q → Bool) (γ : Fin t → Bool × Bool)
    (hout : ∀ a, (legs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2).1 = γ a)
    (b w : Fin q → Fin (r+1))
    (hb : ∀ i, b i = (pick (.inl i)).1) (hw : ∀ i, w i = (pick (.inr (.inl i))).1)
    (hc : (diracWickContractionGraph b w σ).reachableSetoid = ⊤)
    (ht : 2 ≤ t) (hBand : m = 0 → t = 2 →
      RouteBLeafBandAdmissible D (j+1) γ (fun i => κ (.inl i)))
    (v : Fin (r+1)) (hsrc : src v = 0) (hf : f v = 2)
    (hline : (∏ e, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
      (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
      ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (p e)))) ≠ 0)
    (hμ : ∑ l, planeLegMomentum pick slot σ p κ v l = 0) :
    RouteBLeafBandAdmissible D j (fun l => (legs v l).1)
      (fun i => planeLegMomentum pick slot σ p κ v (.inl i)) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- a single vertex
    have hcard := Fintype.card_congr pick
    have hcardS := Fintype.card_congr slot
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at hcard hcardS
    have hFin1 (i : Fin (0 + 1)) : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    have hv : v = 0 := hFin1 v
    subst hv
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hcard hcardS
    have hq : q = 0 := by omega
    have hm : m = 0 := by omega
    have ht2 : t = 2 := by omega
    subst hq hm
    have hAdm := routeB_leafBandAdmissible_of_succ D j γ _ (hBand rfl ht2)
    let E' : Fin (f 0) → Fin t := fun l =>
      Sum.elim (fun x => isEmptyElim x) (Sum.elim (fun x => isEmptyElim x) id) (pick.symm ⟨0, l⟩)
    have hE' (l : Fin (f 0)) : pick.symm ⟨0, l⟩ = .inr (.inr (E' l)) := by
      simp only [E']
      generalize hx : pick.symm ⟨0, l⟩ = x
      rcases x with x | x | x
      · exact isEmptyElim x
      · exact isEmptyElim x
      · rfl
    have hbij : Function.Bijective E' := by
      refine ⟨fun l l' h => ?_, fun a => ?_⟩
      · have h1 := hE' l
        have h2 := hE' l'
        rw [h] at h1
        have h3 := h1.trans h2.symm
        have h4 := pick.symm.injective h3
        exact eq_of_heq (Sigma.mk.inj_iff.mp h4).2
      · obtain ⟨⟨i, l⟩, hh⟩ : ∃ x : Σ i : Fin (0 + 1), Fin (f i), x = pick (.inr (.inr a)) :=
          ⟨_, rfl⟩
        have hi : i = 0 := hFin1 i
        subst hi
        refine ⟨l, ?_⟩
        have h1 := hE' l
        rw [hh, Equiv.symm_apply_apply] at h1
        exact (Sum.inr.inj (Sum.inr.inj h1)).symm
    let E := Equiv.ofBijective E' hbij
    have hAdm' := routeB_leafBandAdmissible_comp_equiv D j E γ (fun i => κ (.inl i)) hAdm
    have hα : (fun l => (legs 0 l).1) = γ ∘ E := by
      funext l
      have hpick : pick (.inr (.inr (E' l))) = ⟨0, l⟩ := by
        rw [← hE' l, Equiv.apply_symm_apply]
      have h1 := congrArg (fun x : Σ i, Fin (f i) => (legs x.1 x.2).1) hpick
      exact h1.symm.trans (hout (E' l))
    have hκ : (fun i => planeLegMomentum pick slot σ p κ 0 (.inl i)) = (fun i => κ (.inl i)) ∘ E := by
      funext l
      simp [planeLegMomentum, hE' l, E]
    rw [hα, hκ]
    exact hAdm'
  · have hcontr := routeB_exists_contractedLeg_of_connected pick σ b w hb hw hc hr v
    exact routeB_quadraticChild_leafBandAdmissible D g j pick slot σ p κ χ v hsrc hf
      (fun l => (legs v l).1) hline hμ hcontr

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
