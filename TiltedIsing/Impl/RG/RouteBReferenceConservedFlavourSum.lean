-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedMatchingLabels
public import TiltedIsing.Impl.Reference.PlaneFourierReadout

/-! # The line-flavour sum of a fixed-word retained matching -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- A fixed-word plane term can be summed over line flavours with the complete label
mask. The fast chirality match fixes one flavour for each line. The retained part of
the mask is the exterior colour condition. -/
theorem routeB_fixedWordMatching_sum_flavours
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {out : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (γ : Fin f → Bool × Bool) :
    let R := planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
      (selectedPlaneVertexInput s B col) μ σ
    let M (ω : Fin s.q → Fin 2) := ∀ v,
      (Prod.fst ∘ s.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω γ
        (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1
    (if (Prod.fst ∘ out) = γ then R else 0) = ∑ ω, if M ω then R else 0 := by
  intro R M
  let χ := selectedPlaneBlackColour s
  let ψ := selectedPlaneWhiteColour s
  let ω₀ (i : Fin s.q) := flavourOfChirality D (ψ i)
  let chir (ω : Fin 2) := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1)
  have hFrom (ω : Fin s.q → Fin 2) (h : M ω) :
      (Prod.fst ∘ out) = γ ∧ (∀ i, χ (σ i) = ψ i) ∧ ω = ω₀ := by
    have hRead (k : Fin s.q ⊕ (Fin s.q ⊕ Fin f)) :
        (s.legs (s.pick k).1 (s.pick k).2).1 =
          (routeBRetainedMatchingLegs D σ ω γ (fun _ => JetMultiIndex.zero) k).1 := by
      simpa only [Function.comp_apply, Sigma.eta, Equiv.symm_apply_apply] using
        congrFun (h (s.pick k).1) (s.pick k).2
    have hB (i : Fin s.q) : χ i = chir (ω (σ.symm i)) := congrArg Prod.fst (hRead (.inl i))
    have hW (i : Fin s.q) : ψ i = chir (ω i) := congrArg Prod.fst (hRead (.inr (.inl i)))
    refine ⟨?_, ?_, ?_⟩
    · funext l
      change (out l).1 = γ l
      rw [← s.output l]
      exact hRead (.inr (.inr l))
    · intro i
      rw [hB, Equiv.symm_apply_apply, hW]
    · funext i
      apply flavour_eq_of_chirality D
      rw [decide_chirality_flavourOfChirality]
      exact (hW i).symm
  have hTo (hγ : (Prod.fst ∘ out) = γ) (hχ : ∀ i, χ (σ i) = ψ i) : M ω₀ := by
    intro v
    funext l
    obtain ⟨k,hk⟩ := s.pick.surjective ⟨v,l⟩
    change (s.legs (⟨v,l⟩ : Σ v, Fin (s.fields v)).1 (⟨v,l⟩ : Σ v, Fin (s.fields v)).2).1 = _
    rw [← hk, Equiv.symm_apply_apply]
    rcases k with i | i | i
    · apply Prod.ext
      · change χ i = chir (ω₀ (σ.symm i))
        rw [show chir (ω₀ (σ.symm i)) = ψ (σ.symm i) from decide_chirality_flavourOfChirality D _]
        simpa only [Equiv.apply_symm_apply] using hχ (σ.symm i)
      · exact s.black i
    · apply Prod.ext
      · exact (decide_chirality_flavourOfChirality D (ψ i)).symm
      · exact s.white i
    · rw [s.output i]
      exact congrFun hγ i
  by_cases hγ : (Prod.fst ∘ out) = γ
  · rw [ite_eq_left hγ, Finset.sum_eq_single ω₀]
    · by_cases hχ : ∀ i, χ (σ i) = ψ i
      · rw [ite_eq_left (hTo hγ hχ)]
      · have hZero : R = 0 := by
          unfold R planeRoutedReadoutTerm
          split <;> simp [χ, ψ, hχ]
        simp [hZero]
    · intro ω _ hne
      exact ite_eq_right (fun h => hne (hFrom ω h).2.2)
    · simp
  · rw [ite_eq_right hγ]
    symm
    exact Finset.sum_eq_zero fun ω _ => ite_eq_right (fun h => hγ (hFrom ω h).1)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
