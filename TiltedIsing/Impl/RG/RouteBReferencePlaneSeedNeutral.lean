-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance

/-! # Flavour support of the all-order plane seed and preparation -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The pinned UV-first coefficients give zero mass to a nonneutral
incoming plane word, at every source length. -/
theorem packet9RouteBReferencePlaneSeed_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (hV : V.PinnedViaUV D)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
    (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) :
    packet9RouteBReferencePlaneSeed D g c V hfin f n β col = 0 := by
  classical
  obtain ⟨ω, hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral D (Prod.fst ∘ β) hβ
  rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he]
  split
  · apply Finset.sum_eq_zero
    intro χ _
    have hμ : routeBReferenceUVMeasure D g V f n hf χ (fun l => (β l).1) (hfin _ _ _ _ _) = 0 := by
      unfold routeBReferenceUVMeasure
      apply referenceUV_sumCoefficients_eq_zero
      intro r
      rw [RouteBReferenceOrders.neutral_of_pinnedViaUV hV f n hf χ (fun l => (β l).1) ω hω r, smul_zero]
    rw [hμ, smul_zero]
  · rfl

/-- Preparation preserves the zero sector. The only subtracted contact
has opposite field colours of the same chirality. -/
theorem packet9RouteBReference_prepared_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f n : ℕ} (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
    (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) (hU : U f n β col = 0) :
    prepared D g j U f n β col = 0 := by
  classical
  unfold prepared
  rw [hU, smul_zero]
  rcases f with _ | _ | _ | f
  · simp
  · simp
  · cases n with
    | zero =>
      change 0 - VectorMeasure.dirac 0 (∑ a : Fin 2,
        if (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
            selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
        then nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a)
        else 0) = 0
      have hpair : (fun k => (β k).1) ≠ nativePositionLocalPairColors (β 0).1.1 := by
        intro h
        apply hβ
        change PlaneFlavourNeutral D (fun k => (β k).1)
        rw [h]
        exact planeFlavourNeutral_localPairColors D (β 0).1.1
      simp [hpair]
    | succ n => simp
  · simp

private theorem planeColourCharge_flip (D : AdaptedInfraredCutoffData) (c d : Bool) :
    planeColourCharge D (c,!d) = -planeColourCharge D (c,d) := by
  apply eq_neg_of_add_eq_zero_left
  cases d
  · exact planeColourCharge_true_add_false D c
  · rw [add_comm]
    exact planeColourCharge_true_add_false D c

/-- The signed alternation of prepared incoming words preserves the
vanishing of nonneutral sectors, including the reversal of cut bits. -/
theorem packet9RouteBReference_alternated_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    {f n : ℕ} (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
    (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β))
    (hB : ∀ β', ¬ PlaneFlavourNeutral D (Prod.fst ∘ β') → B f n β' col = 0) :
    (∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro π _
  have hn : ¬ PlaneFlavourNeutral D (fun l => ((β (π l)).1.1, !(β (π l)).1.2)) := by
    intro h
    apply hβ
    change (∑ l, planeColourCharge D ((β (π l)).1.1, !(β (π l)).1.2)) = 0 at h
    simp_rw [planeColourCharge_flip, Finset.sum_neg_distrib] at h
    rw [Equiv.sum_comp π (fun l => planeColourCharge D (β l).1), neg_eq_zero] at h
    exact h
  rw [hB (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) hn,
    VectorMeasure.map_zero, smul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
