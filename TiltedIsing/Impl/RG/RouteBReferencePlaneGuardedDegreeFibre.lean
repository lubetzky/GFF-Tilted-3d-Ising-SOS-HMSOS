-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneDegreeFibreSum
import TiltedIsing.Impl.RG.RouteBReferenceConservedFibreGuards
import TiltedIsing.Impl.RG.RouteBReferenceContractedPickFinite

/-! # The guarded plane contribution at a contracted degree -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At a contracted degree, the plane receiver splits by ordered source owner
and complete child word. Charge neutrality removes the rejected words at
their actual child coefficients. -/
theorem routeB_planeGuardedDegreeFibre_eq_datum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ} (hf : 0 < f)
    (k : RouteBContractedDegreeKey)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (hB : ∀ n t (legs : ReceiverLegs n) (c : Fin t → Fin 3),
      2 ≤ n → Even n → t ≤ m →
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs) → B n t legs c = 0) :
    let μ : Slots f m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    (∑' d : {d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β //
      routeB_planeOccurrenceDegreeKey d.2 = some k},
      ∑ ξ : Equiv.Perm (Fin f), (ξ.sign : ℂ) *
        if Prod.fst ∘ d.val.1 = (planeColourOfLabel D ∘ α) ∘ ξ then
          routeB_retainedExteriorRead D g j d.val.2 B col
            (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
        else 0) =
      ((k.1+1).factorial : ℂ)⁻¹ *
        ∑ owner : Fin m → Fin (k.1+1), ∑ legs : ∀ v, ReceiverLegs (k.2.val v+2),
          if ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ legs v) then
            ∑' p : RouteBFixedWordPick f legs,
              routeB_fixedWordPlaneDatumRead D g j legs k.2.property
                (routeBItem5OrderedKeep owner) (routeBItem5OrderedKeep_strictMono owner)
                α u η B col p
          else 0 := by
  intro μ
  let E := routeB_planeOccurrenceDegreeFibreEquiv f m k
  let Words := ∀ v, ReceiverLegs (k.2.val v+2)
  let Pick (legs : Words) := RouteBFixedWordContractedPick (fun v => k.2.val v+2)
    (fun v l => (legs v l).1) f
  let read (d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β) :=
    ∑ ξ : Equiv.Perm (Fin f), (ξ.sign : ℂ) *
      if Prod.fst ∘ d.1 = (planeColourOfLabel D ∘ α) ∘ ξ then
        routeB_retainedExteriorRead D g j d.2 B col
          (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
      else 0
  let term (legs : Words) (owner : Fin m → Fin (k.1+1)) (p : Pick legs) :=
    read (E.symm ⟨legs, owner, p⟩).val
  letI (legs : Words) : Finite (Pick legs) :=
    routeB_fixedWordContractedPick_finite _ _
  letI (legs : Words) : Fintype (Pick legs) := Fintype.ofFinite _
  have hZero (legs : Words) (owner : Fin m → Fin (k.1+1)) (p : Pick legs)
      (hn : ¬ ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ legs v)) : term legs owner p = 0 := by
    obtain ⟨v,hv⟩ := not_forall.mp hn
    let P := routeBFixedWordContractedPickEquiv k.2.property hf (fun v l => (legs v l).1)
    rcases hCut : P.symm p with ⟨⟨K,cut⟩,hdeg,hK⟩
    have hPick : P ⟨⟨K,cut⟩,hdeg,hK⟩ = p := by
      rw [← hCut, P.apply_symm_apply]
    subst f
    let keep := routeBItem5OrderedKeep owner
    let hord := routeBItem5OrderedKeep_strictMono owner
    let L := finiteWindowRetainedPickFibreEquiv k.2.property
      (fun v => Nat.zero_lt_succ (k.2.val v+1)) legs K keep hord
    obtain ⟨ξ,hξ⟩ := L.surjective cut
    rw [← hPick, ← hξ]
    change read (E.symm ⟨legs,owner,P ⟨⟨K,L ξ⟩,rfl,hK⟩⟩).val = 0
    rw [routeB_planeOccurrenceDegreeFibre_symm_retainedShape k legs owner K hK ξ]
    let S := finiteWindowRetainedShape k.2.property
      (fun v => Nat.zero_lt_succ (k.2.val v+1)) legs K keep hord ξ
    have hSource : S.sources v ≤ m := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun l : Fin (S.sources v) => S.sourceSlots.symm ⟨v,l⟩)
        (fun _ _ h => Fin.ext (congrArg (fun a => a.2.val) (S.sourceSlots.symm.injective h)))
    have hChild : selectedPlaneVertexInput S B col v = 0 :=
      hB _ _ _ _ (by change 2 ≤ k.2.val v+2; omega) (k.2.property v) hSource hv
    apply Finset.sum_eq_zero
    intro π _
    change (π.sign : ℂ) * (if _ then routeB_retainedExteriorRead D g j S B col _ else 0) = 0
    rw [routeB_retainedExteriorRead_eq_zero_of_zeroChild D g j S B col _ v hChild]
    simp
  change (∑' d : {d : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β //
    routeB_planeOccurrenceDegreeKey d.2 = some k}, read d.val) = _
  rw [← E.symm.tsum_eq (fun d => read d.val)]
  change (∑' x : Σ legs : Words, (Fin m → Fin (k.1+1)) × Pick legs,
    term x.1 x.2.1 x.2.2) = _
  simp only [tsum_fintype, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun owner _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun legs _ => ?_
  by_cases hn : ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ legs v)
  · rw [if_pos hn]
    simpa only [tsum_fintype] using
      routeB_planeDegreeFixedWordSum_eq_datum D g j hf k legs owner α u η B col
  · rw [if_neg hn, mul_zero]
    exact Finset.sum_eq_zero fun p _ => hZero legs owner p hn

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
