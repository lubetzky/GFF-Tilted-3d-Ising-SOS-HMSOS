-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedLoop
public import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import Mathlib.Tactic

/-! # The common conserved vertex charge on the retained allocation -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The Fermi offsets drop out on each neutral child word. Its charge is then the sum
of the signed external field momenta and the actual ordered source momenta placed there. -/
theorem routeB_retainedCharge_eq_latticeCharge
    {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (hPick : ∀ i, (pick (.inr (.inr i))).1 = A.owner (Fin.natAdd (q+q) i))
    (slot : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q)) (p : Fin 2 → ℝ × ℝ)
    (ω : Fin q → Fin 2) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (v : Fin (r+1))
    (hNeutral : ∑ l, referenceFlavorCharge
      (routedSlotLabels σ ω α ((A.words v).get l)) = 0) :
    retainedCharge (retainedVertex pick slot)
      (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
        (fun l => referenceWickCenterMomentum (η l))) v =
      A.wickCenterCharges σ p ω α u v +
        referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0) := by
  rw [wickCenterCharges_eq_retainedCharge A σ p ω α u v hNeutral]
  unfold retainedCharge retainedVertex planeRetainedMomenta
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, referenceWickCenterMomentum_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, hPick, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    by_cases h : (slot l).1 = v <;> simp [h, referenceWickCenterMomentum_zero]

/-- Reordering the retained slots changes the momentum array and the vertex map by the
same permutation. Source ordinals are unaffected. -/
theorem routeB_retainedCharge_exchangedPick
    {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (slot : Fin m → Σ i, Fin (src i)) (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin f))
    (κ : Fin f ⊕ Fin m → ReferenceSamplingPlane) :
    retainedCharge (retainedVertex (exchangedPick (relabelPick pick b w p)) slot)
      (κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) = retainedCharge (retainedVertex pick slot) κ := by
  funext v
  unfold retainedCharge
  refine Fintype.sum_equiv (Equiv.sumCongr p (Equiv.refl (Fin m))) _ _ fun k => ?_
  rcases k with k | k <;> simp [retainedVertex, Function.comp_apply]

/-- Once the ordered child slots are identified, the charge of a conserved retained
plane matching is the neutral lattice routing charge with the same source owners. -/
theorem routeB_retainedMatching_charge_eq_of_orderedWords
    {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (slot : Fin m → Σ i, Fin (src i)) (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin f))
    (p₀ : Fin 2 → ℝ × ℝ) (ω : Fin q → Fin 2) (α : Fin f → Fin 4)
    (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hd : ∀ v, d v = (A.words v).length) (π : ∀ v, Equiv.Perm (Fin (d v))) :
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let ω' := ω ∘ (σ.trans b.symm).symm
    let κ : Fin f ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    (∀ v k, (A.words v).get (Fin.cast (hd v) k) = slotEnum q f (pick'.symm ⟨v,π v k⟩)) →
    (∀ v, ∑ l, referenceFlavorCharge
      (routedSlotLabels τ ω' (α ∘ p) ((A.words v).get l)) = 0) →
    retainedCharge (retainedVertex pick slot) κ = fun v =>
      A.wickCenterCharges τ p₀ ω' (α ∘ p) (u ∘ p) v +
        referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0) := by
  intro pick' τ ω' κ hWords hNeutral
  have hOwner (l : Fin q ⊕ (Fin q ⊕ Fin f)) : A.owner (slotEnum q f l) = (pick' l).1 := by
    rcases hl : pick' l with ⟨v,k⟩
    let i := Fin.cast (hd v) ((π v).symm k)
    have h := hWords v ((π v).symm k)
    rw [Equiv.apply_symm_apply, ← hl, Equiv.symm_apply_apply] at h
    rw [← h]
    exact A.support v _ (List.get_mem _ i)
  have hPick (l : Fin f) : (pick' (.inr (.inr l))).1 = A.owner (Fin.natAdd (q+q) l) := by
    simpa only [slotEnum_inr_inr] using (hOwner (.inr (.inr l))).symm
  have hκ : κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m)) = Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign ((α ∘ p) l) • (u ∘ p) l))
      (fun l => referenceWickCenterMomentum (η l)) := by
    funext l
    rcases l with l | l <;> rfl
  rw [← routeB_retainedCharge_exchangedPick pick slot b w p κ, hκ]
  exact funext fun v =>
    routeB_retainedCharge_eq_latticeCharge A pick' hPick slot τ p₀ ω' (α ∘ p) (u ∘ p) η v (hNeutral v)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
