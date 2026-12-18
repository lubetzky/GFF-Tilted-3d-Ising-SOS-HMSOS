-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryExchangeShape

/-! # The charge exchange of the profile rows

The row of the exchanged shape and the inverse matching, with words `U`, is the row of the shape
with words `routeBFlipWords U`: the sign `(-1)^q` of the occurrence family is cancelled by the sign
of the routed readout. Summing over the shapes of a fibre of the allocation datum gives the same
identity for the sums of the rows. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem routeB_exchange_alg (a o w d R e : ℂ) (h : e * e = 1) :
    a * o * (e * w) * (d * (e * R)) = a * o * w * (d * R) := by
  linear_combination (a * o * w * d * R) * h

/-- The row of the exchanged shape with the inverse matching is the row of the shape with the
flipped words. -/
theorem routeBFieldProfileJetRow_exchange
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (out' : Fin t → SelectedPlaneLeg)
    (hout : ∀ k, routeBFlipLeg (out k) = out' k)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (σ : Equiv.Perm (Fin s.q)) :
    routeBFieldProfileJetRow D g j (s.exchange out' hout) κ U col σ⁻¹ =
      routeBFieldProfileJetRow D g j s κ (routeBFlipWords U) col σ := by
  classical
  have hχ : selectedPlaneBlackColour (s.exchange out' hout) = selectedPlaneWhiteColour s := by
    refine funext fun (k : Fin s.q) => ?_
    change (routeBFlipLeg (s.legs (exchangedPick s.pick (.inl k)).1
      (exchangedPick s.pick (.inl k)).2)).1.1 = _
    rw [exchangedPick_inl]
    rfl
  have hψ : selectedPlaneWhiteColour (s.exchange out' hout) = selectedPlaneBlackColour s := by
    refine funext fun (k : Fin s.q) => ?_
    change (routeBFlipLeg (s.legs (exchangedPick s.pick (.inr (.inl k))).1
      (exchangedPick s.pick (.inr (.inl k))).2)).1.1 = _
    rw [exchangedPick_inr_inl]
    rfl
  have hq : ((-1 : ℂ) ^ s.q) * (-1) ^ s.q = 1 := by
    rw [← mul_pow]; simp
  unfold routeBFieldProfileJetRow
  simp only []
  rw [s.exchange_wickSign out' hout, s.exchange_family out' hout, hχ, hψ]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have hRead := routeB_legReadout_exchange D (g : ℂ) j (selectedPlaneOccurrenceFamily s) s.pick
    (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
    (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ v l)) s.sourceSlots
    (fun v => routeBFlipWords U (s.fields v) (s.sources v) (fun l => ((s.legs v l).1, δ v l))
      (fun i => col (s.sourceSlots.symm ⟨v, i⟩))) κ hκ σ
  have hpf : ∀ (x : Fin t) (p p' : Σ i, Fin (s.fields i)), p = p' →
      planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl x))
        (selectedPlaneDirections (((routeBFlipLeg (s.legs p.1 p.2)).1, δ p.1 p.2))) =
      planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl x))
        (selectedPlaneDirections (((s.legs p'.1 p'.2).1, δ p'.1 p'.2))) := by
    intro x p p' h
    subst h
    rfl
  have hP : (∏ x : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl x))
        (selectedPlaneDirections (((s.exchange out' hout).legs ((s.exchange out' hout).pick (.inr (.inr x))).1
          ((s.exchange out' hout).pick (.inr (.inr x))).2).1, δ ((s.exchange out' hout).pick (.inr (.inr x))).1
          ((s.exchange out' hout).pick (.inr (.inr x))).2))) =
      ∏ x : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl x))
        (selectedPlaneDirections (((s.legs (s.pick (.inr (.inr x))).1
          (s.pick (.inr (.inr x))).2).1, δ (s.pick (.inr (.inr x))).1
          (s.pick (.inr (.inr x))).2))) :=
    Finset.prod_congr rfl fun x _ => hpf x _ _ (exchangedPick_inr_inr s.pick x)
  have hR : planeRoutedReadoutTerm D (g : ℂ) j (exchangedFamily (selectedPlaneOccurrenceFamily s))
      (s.exchange out' hout).pick 0 (selectedPlaneWhiteColour s) (selectedPlaneBlackColour s)
      (fun v => selectedPlaneDirections ∘ fun l => (((s.exchange out' hout).legs v l).1, δ v l)) (s.exchange out' hout).sourceSlots
      (fun v => U ((s.exchange out' hout).fields v) ((s.exchange out' hout).sources v) (fun l => (((s.exchange out' hout).legs v l).1, δ v l))
        (fun i => col ((s.exchange out' hout).sourceSlots.symm ⟨v, i⟩))) κ σ⁻¹ =
      (-1) ^ s.q * planeRoutedReadoutTerm D (g : ℂ) j (selectedPlaneOccurrenceFamily s) s.pick 0
        (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
        (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ v l)) s.sourceSlots
        (fun v => routeBFlipWords U (s.fields v) (s.sources v) (fun l => ((s.legs v l).1, δ v l))
          (fun i => col (s.sourceSlots.symm ⟨v, i⟩))) κ σ := hRead
  rw [hP]
  erw [hR]
  exact routeB_exchange_alg _ _ _ _ _ _ hq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
