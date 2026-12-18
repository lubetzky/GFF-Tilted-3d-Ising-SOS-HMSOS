-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedPreparedLoop
public import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorOrder
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedMatchingLabels
import TiltedIsing.Impl.RG.RouteBReferenceConservedFlavourSum

/-! # Rejected terms in the conserved lattice and plane matching sums -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- One failed child mask or nonzero child charge makes the actual allocated lattice
loop vanish. The rejection is independent of the routed loop momenta. -/
theorem routeB_allocatedPreparedLoop_eq_zero_of_rejectedChild
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (σ : Equiv.Perm (Fin d.pairs)) (ω : Fin d.pairs → Fin 2)
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (v : Fin (r+1))
    (h : ¬ (d.mask v (fun l => (routedSlotLabels σ ω α ((d.family.words v).get l),
      JetMultiIndex.zero)) ∧
      (∑ l, referenceFlavorCharge (routedSlotLabels σ ω α ((d.family.words v).get l))) = 0)) :
    routeBAllocatedPreparedLoop D z j B d owner σ ω hc α u η col = 0 := by
  unfold routeBAllocatedPreparedLoop
  dsimp only [Function.comp_apply]
  rw [show (∫ k, _) = (∫ k, (0 : ℂ)) from integral_congr_ae
    (Filter.Eventually.of_forall fun k => by
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right h), mul_zero])]
  simp

/-- A charged input with zero coefficient measure gives zero for every matching,
including those that pass the geometric and chirality tests. -/
theorem routeB_planeMatching_eq_zero_of_zeroChild
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {out : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (v : Fin (s.r+1)) (h : selectedPlaneVertexInput s B col v = 0) :
    planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun i l => selectedPlaneDirections (s.legs i l)) s.sourceSlots
      (selectedPlaneVertexInput s B col) μ σ = 0 := by
  unfold planeRoutedReadoutTerm
  split_ifs
  · rw [show (∫ k, _ ∂_) = (0 : ℂ) from integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun k => by
        rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero] <;>
          first | rfl | (rw [h]; simp [planeLeafReadout])), mul_zero, mul_zero]
  · rfl
  · rfl

/-- Inserting the full matching-colour test and child neutrality into the actual
ordered plane read preserves its value. Disconnected matchings are already
zero in the routed read. -/
theorem routeB_retainedExteriorRead_eq_guardedMatchingSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {out : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane) (γ : Fin f → Bool × Bool)
    (hB : ∀ v, ¬ PlaneFlavourNeutral D (Prod.fst ∘ s.legs v) →
      selectedPlaneVertexInput s B col v = 0) :
    let A := selectedPlaneOccurrenceFamily s
    let T := ∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (μ (.inl l)) (selectedPlaneDirections (out l))
    (if (Prod.fst ∘ out) = γ then routeB_retainedExteriorRead D g j s B col μ else 0) =
      T * (selectedPlaneOccurrenceFactor s * (A.wickSign *
        ∑ σ : Equiv.Perm (Fin s.q), ∑ ω : Fin s.q → Fin 2,
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ ∧
          (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ s.legs v)) ∧
          (∀ v, (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω γ
            (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1) then
          planeRoutedReadoutTerm D g j A s.pick 0
            (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
            (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
            (selectedPlaneVertexInput s B col) μ σ
        else 0)) := by
  intro A T
  let R (σ : Equiv.Perm (Fin s.q)) :=
    planeRoutedReadoutTerm D g j A s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
      (selectedPlaneVertexInput s B col) μ σ
  let M (σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2) :=
    ∀ v, (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω γ
      (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1
  have hSum :
      (if (Prod.fst ∘ out) = γ then ∑ σ, R σ else 0) =
        ∑ σ, ∑ ω, if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ ∧
          (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ s.legs v)) ∧ M σ ω then R σ else 0 := by
    rw [show (if (Prod.fst ∘ out) = γ then ∑ σ, R σ else 0) =
        ∑ σ, if (Prod.fst ∘ out) = γ then R σ else 0 from by split <;> simp_all]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (if (Prod.fst ∘ out) = γ then R σ else 0) =
        ∑ ω, if M σ ω then R σ else 0 from
      routeB_fixedWordMatching_sum_flavours D g j s B col μ σ γ]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hn : ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ s.legs v)
      · simp only [hc, hn, forall_const, true_and]
      · obtain ⟨v, hv⟩ := not_forall.mp hn
        have hR : R σ = 0 := routeB_planeMatching_eq_zero_of_zeroChild D g j s B col μ σ v (hB v hv)
        simp [hn, hR]
    · have hR : R σ = 0 := by simp only [R, planeRoutedReadoutTerm, dite_eq_right hc]
      simp [hc, hR]
  rw [← hSum]
  change (if (Prod.fst ∘ out) = γ then
      T * (selectedPlaneOccurrenceFactor s * (A.wickSign * ∑ σ, R σ)) else 0) =
    T * (selectedPlaneOccurrenceFactor s * (A.wickSign *
      (if (Prod.fst ∘ out) = γ then ∑ σ, R σ else 0)))
  split <;> simp only [mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
