-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourSwitchFull
import Mathlib.Tactic

/-! # Event comparison for hard-core contour gases

The probability comparison of the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Keeping the signed
switching identity gives coefficient 1 for event indicators.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.ContourGas
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : ContourGasCarrier}

/-- A zero-one event observable, on complete contour descriptions. -/
def eventObservable (E : Set (Finset G.Carrier)) (X : Finset G.Carrier) : ℝ :=
  if X ∈ E then 1 else 0

/-- Switching bounds the difference of event probabilities by the actual
exceptional-component probability, with coefficient 1 (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem eventDifference_le_exceptionalProbability
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    (E : Set (Finset G.Carrier)) (hE : ObservableOn A (eventObservable E)) :
    |expectation π (eventObservable E) - expectation ρ (eventObservable E)| ≤
      ∑' p : GasAllowedPair (G := G) L M,
        if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0 := by
  let F := eventObservable E
  have hbound (X : Finset G.Carrier) : |F X| ≤ (1 : ℝ) := by
    dsimp [F, eventObservable]
    split_ifs <;> norm_num
  have hs := coloredSwitch π ρ A F hE
    ⟨1, fun X => hbound X.val.val, fun X => hbound X.val.val⟩
  have hp : Summable (pairProbability π ρ) :=
    (probability_summable π).mul_of_nonneg (probability_summable ρ)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  let H := fun p : GasAllowedPair (G := G) L M =>
    if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0
  have hp0 (p : GasAllowedPair (G := G) L M) : 0 ≤ pairProbability π ρ p := by
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hH : Summable H := hp.of_nonneg_of_le
    (fun p => by dsimp [H]; split_ifs <;> simp [hp0 p])
    (fun p => by dsimp [H]; split_ifs <;> simp [hp0 p])
  rw [hs.2.2.2.1]
  have hnorm (p : GasAllowedPair (G := G) L M) :
      ‖if gasSwitchExceptional (G := G) A p then
        pairProbability π ρ p * (F p.1.val.val - F p.2.val.val) else 0‖ ≤ H p := by
    dsimp [H]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hp0 p)]
      have hd : |F p.1.val.val - F p.2.val.val| ≤ 1 := by
        dsimp [F, eventObservable]
        split_ifs <;> norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (hp0 p)
    · simp
  exact_mod_cast tsum_of_norm_bounded hH.hasSum hnorm

/-- The source connection event, with paths in the present union graph:
a component from an observable type reaches a removed allowed type. -/
def removedComponentEvent (L M A : Set G.Carrier)
    (p : GasAllowedPair (G := G) L M) : Prop :=
  ∃ γ ∈ p.1.val.val ∪ p.2.val.val, γ ∈ L \ M ∧
    ∃ α ∈ A, (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)).Reachable α γ

/-- For nested allowed families the switching exceptional event is exactly
the union-component event of the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem exceptional_iff_removedComponent {L M : Set G.Carrier} (hML : M ⊆ L)
    (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) :
    gasSwitchExceptional (G := G) A p ↔ removedComponentEvent L M A p := by
  have hUL : ∀ γ ∈ p.1.val.val ∪ p.2.val.val, γ ∈ L := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · exact p.1.property hγ
    · exact hML (p.2.property hγ)
  constructor
  · intro he
    by_contra hnone
    apply he
    intro γ hγ
    obtain ⟨hU, α, hα, hpath⟩ := Finset.mem_filter.mp hγ
    refine ⟨hUL γ hU, ?_⟩
    by_contra hM
    exact hnone ⟨γ, hU, ⟨hUL γ hU, hM⟩, α, hα, hpath⟩
  · rintro ⟨γ, hU, ⟨hL, hM⟩, α, hα, hpath⟩ he
    exact hM (he (Finset.mem_filter.mpr ⟨hU, α, hα, hpath⟩)).2

end
end TiltedIsing.Impl.Ising.ContourGas
end
