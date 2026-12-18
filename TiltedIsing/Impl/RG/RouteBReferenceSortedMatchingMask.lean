-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSortedMatchingWords
public import TiltedIsing.Impl.RG.RouteBReferenceConservedWordMask
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedMatchingLabels

/-! # Lattice child guards on the sorted contracted pick -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem routedSlotLabels_cast
    {q f Q F : ℕ} (hq : q = Q) (hf : f = F)
    (σ : Equiv.Perm (Fin Q)) (ω : Fin Q → Fin 2) (α : Fin F → Fin 4)
    (l : Fin (q+q+f)) :
    routedSlotLabels ((finCongr hq).symm.permCongr σ) (ω ∘ finCongr hq) (α ∘ finCongr hf) l =
      routedSlotLabels σ ω α (Fin.cast (by rw [hq, hf]) l) := by
  subst Q F
  rfl

/-- At a sorted pick the expanded lattice guard is exactly the matching-colour
guard for the fixed neutral child. The mask reads the complemented polarity
of the same word and the local permutation preserves its flavour sum. -/
theorem routeB_sortedMatching_childGuard_iff_of_sortedSlots
    (D : AdaptedInfraredCutoffData) {r : ℕ} {d : Fin (r+1) → ℕ}
    (β : ∀ v, Fin (d v+2) → Bool × Bool)
    (K : NativePositionRetainedSubset (fun v => d v+2) β)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (he : ∀ v, Even (d v+2))
    (pick : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ v, Fin (d v+2))
    (b w σ : Equiv.Perm (Fin K.pairs)) (t : Equiv.Perm (Fin K.degree))
    (ω : Fin K.pairs → Fin 2) (α : Fin K.degree → Fin 4) (v : Fin (r+1))
    (hN : PlaneFlavourNeutral D (β v)) :
    let L := planeLatticeDatum K π he
    let E := finCongr (planeLatticeDatum_pairs K π he)
    let e := finCongr (planeLatticeDatum_external K π he)
    let τ := E.symm.permCongr (((wickRelabel b w).symm σ)⁻¹)
    let ω' := (ω ∘ (σ.trans b.symm).symm) ∘ E
    let lab := routedSlotLabels τ ω' ((α ∘ t) ∘ e) ∘ (L.family.words v).get
    let pick' := exchangedPick (relabelPick pick b w t)
    (∀ l : Fin (d v+2),
      Fin.cast (congrArg₂ (fun q f : ℕ => q+q+f)
        (planeLatticeDatum_pairs K π he) (planeLatticeDatum_external K π he))
        ((L.family.words v).get (Fin.cast (L.length v).symm l)) =
        slotEnum K.pairs K.degree (pick'.symm ⟨v,π v l⟩)) →
    (((∀ l : Fin (d v+2), β v (π v l) = planeColourOfLabel D (lab (Fin.cast (L.length v).symm l))) ∧
      (L.mask v (fun l => (lab l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (lab l)) = 0)) ↔
      β v = fun l => (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α)
        (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1) := by
  intro L E e τ ω' lab pick' hSlot
  let γ (l : Fin (d v+2)) := (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α)
    (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1
  have hLab (l : Fin (d v+2)) : planeColourOfLabel D (lab (Fin.cast (L.length v).symm l)) =
      γ (π v l) := by
    have h := routedSlotLabels_cast (planeLatticeDatum_pairs K π he)
      (planeLatticeDatum_external K π he) (((wickRelabel b w).symm σ)⁻¹)
      (ω ∘ (σ.trans b.symm).symm) (α ∘ t)
      ((L.family.words v).get (Fin.cast (L.length v).symm l))
    have hPick : ((blockExchange K.pairs K.degree).trans (blockPerm b w t))
        (pick'.symm ⟨v,π v l⟩) = pick.symm ⟨v,π v l⟩ := by
      apply pick.injective
      change pick' (pick'.symm ⟨v,π v l⟩) = pick (pick.symm ⟨v,π v l⟩)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hSlot l] at h
    exact (congrArg (planeColourOfLabel D) h).trans (by
      simpa only [hPick, γ] using routeB_retainedMatchingLegs_eq_routedSlotLabels D b w σ t ω α
        (fun _ => JetMultiIndex.zero) (pick'.symm ⟨v,π v l⟩))
  constructor
  · intro h
    funext l
    obtain ⟨k, rfl⟩ := (π v).surjective l
    exact (h.1 k).trans (hLab k)
  · intro h
    have hc (l : Fin (d v+2)) :
        planeColourOfLabel D (lab (Fin.cast (L.length v).symm l)) = β v (π v l) :=
      (hLab l).trans (congrFun h (π v l)).symm
    exact ⟨fun l => (hc l).symm,
      (routeB_orderedWordMask_neutral_iff D L v (π v) (β v) lab hc).mpr
        ⟨fun _ => rfl, hN⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
