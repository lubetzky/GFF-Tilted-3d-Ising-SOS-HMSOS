-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordDatumSum
public import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorSum

/-! # The retained plane occurrence in the grouped signed datum sum -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- After the occurrence normalization the grouped plane term is the literal
masked retained read. Its fast flavours have been summed and its exterior
derivatives come from the labels of the very same pick. -/
theorem routeB_fixedWordPlaneDatumRead_eq_exteriorRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3) (a : RouteBFixedWordPick f legs) :
    let K := a.val.1
    let e := finCongr a.property.1
    let p := (finiteWindowRetainedPickFibreEquiv he (fun v => Nat.zero_lt_succ (d v+1))
      legs K keep hkeep).symm a.val.2
    let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p
    let β l := let x := K.pick (.inr (.inr (p l))); legs x.1 x.2
    let κ : Slots K.degree m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α (e l)) • u (e l)))
      (fun l => referenceWickCenterMomentum (η l))
    selectedPlaneOccurrenceFactor s * routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η B col a =
      if (Prod.fst ∘ β) = planeColourOfLabel D ∘ (α ∘ e) then
        routeB_retainedExteriorRead D g j s B col κ else 0 := by
  intro K e p s β κ
  change selectedPlaneOccurrenceFactor s *
    (∑ σ, ∑ ω, routeB_planeGuardedMatchingTerm D g j s B col κ (α ∘ e) σ ω) = _
  simp_rw [routeB_planeGuardedMatchingTerm_sum_flavours]
  by_cases h : (Prod.fst ∘ (fun l => legs (K.pick (.inr (.inr (p l)))).1
      (K.pick (.inr (.inr (p l)))).2)) = planeColourOfLabel D ∘ (α ∘ e)
  · have hβ : (Prod.fst ∘ β) = planeColourOfLabel D ∘ (α ∘ e) := h
    simp only [h, hβ, ite_true, ← Finset.mul_sum]
    unfold routeB_retainedExteriorRead
    have hDer : (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (κ (.inl l)) (selectedPlaneDirections (s.legs (s.pick (.inr (.inr l))).1
          (s.pick (.inr (.inr l))).2))) =
      ∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (κ (.inl l)) (selectedPlaneDirections (β l)) :=
      Finset.prod_congr rfl fun l _ => congrArg
        (planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl l)) ∘ selectedPlaneDirections)
        (s.output l)
    rw [hDer]
    ac_rfl
  · have hβ : ¬ (Prod.fst ∘ β) = planeColourOfLabel D ∘ (α ∘ e) := h
    simp only [h, hβ, ite_false, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
