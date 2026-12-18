-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
public import TiltedIsing.Impl.Reference.PlaneRowsZero
public import TiltedIsing.Impl.Reference.PlaneFlavourConservation

/-! # The flavour-neutral sectors of the all-order plane occurrence sum -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

private theorem selectedPlane_mismatch_of_not_neutral (D : AdaptedInfraredCutoffData)
    {t n : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := n) out)
    (hIn : ∀ i, PlaneFlavourNeutral D (Prod.fst ∘ s.legs i))
    (hOut : ¬ PlaneFlavourNeutral D (Prod.fst ∘ out)) (σ : Equiv.Perm (Fin s.q)) :
    ∃ i, selectedPlaneBlackColour s (σ i) ≠ selectedPlaneWhiteColour s i := by
  classical
  by_contra! hMatch
  apply hOut
  let Q (l : Fin s.q ⊕ (Fin s.q ⊕ Fin t)) :=
    planeColourCharge D (s.legs (s.pick l).1 (s.pick l).2).1
  have hTotal : ∑ l, Q l = 0 := by
    let F (l : Σ v, Fin (s.fields v)) := planeColourCharge D (s.legs l.1 l.2).1
    change ∑ l, F (s.pick l) = 0
    rw [s.pick.sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    exact Finset.sum_eq_zero fun v _ => hIn v
  have hPair : (∑ i, Q (.inl i)) + (∑ i, Q (.inr (.inl i))) = 0 := by
    rw [← Equiv.sum_comp σ (fun i => Q (.inl i)), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have hb : (s.legs (s.pick (.inl (σ i))).1 (s.pick (.inl (σ i))).2).1 =
        (selectedPlaneBlackColour s (σ i), true) := Prod.ext rfl (s.black _)
    have hw : (s.legs (s.pick (.inr (.inl i))).1 (s.pick (.inr (.inl i))).2).1 =
        (selectedPlaneWhiteColour s i, false) := Prod.ext rfl (s.white _)
    dsimp only [Q]
    rw [hb, hw, hMatch]
    exact planeColourCharge_true_add_false D _
  have hRet (l : Fin t) : Q (.inr (.inr l)) = planeColourCharge D (out l).1 :=
    congrArg (fun a : SelectedPlaneLeg => planeColourCharge D a.1) (s.output l)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, hPair, zero_add] at hTotal
  change (∑ l, planeColourCharge D (out l).1) = 0
  simpa only [hRet] using hTotal

/-- The occurrence measure on a nonneutral output is zero. If a child
is nonneutral its coefficient vanishes, and otherwise every possible
matching has a chirality mismatch. -/
theorem selectedPlaneOccurrenceRow_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {t n : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := n) out)
    (U : SelectedPlaneWords) (col : Fin n → Fin 3) (anchor : Fin t ⊕ Fin n)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput s U col i).variation]
    (hInput : ∀ i, ¬ PlaneFlavourNeutral D (Prod.fst ∘ s.legs i) →
      selectedPlaneVertexInput s U col i = 0)
    (hOut : ¬ PlaneFlavourNeutral D (Prod.fst ∘ out)) :
    let A := selectedPlaneOccurrenceFamily s
    let V := selectedPlaneVertexInput s U col
    (∀ H : histories s,
      Integrable (fun y : PlacedBlocks s.fields s.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor s * planeHistoryDensityAt D g j A s.pick
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
          (fun i l => selectedPlaneDirections (s.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement A s.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
      selectedPlaneOccurrenceRow s D g j U col anchor = 0 := by
  classical
  intro A V hInt
  unfold selectedPlaneOccurrenceRow
  by_cases hIn : ∀ i, PlaneFlavourNeutral D (Prod.fst ∘ s.legs i)
  · exact planeHistoryRowSum_eq_zero_of_mismatch D g j hz A s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s) (fun i k => selectedPlaneDirections (s.legs i k))
      s.sourceSlots anchor V (selectedPlaneOccurrenceFactor s) (fun H => by simpa only [one_mul] using hInt H)
      (selectedPlane_mismatch_of_not_neutral D s hIn hOut)
  · obtain ⟨v,hv⟩ := not_forall.mp hIn
    exact planeHistoryRowSum_eq_zero_of_exists_zero D g j A s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s) (fun i k => selectedPlaneDirections (s.legs i k))
      s.sourceSlots anchor V (selectedPlaneOccurrenceFactor s) v (hInput v hv)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
