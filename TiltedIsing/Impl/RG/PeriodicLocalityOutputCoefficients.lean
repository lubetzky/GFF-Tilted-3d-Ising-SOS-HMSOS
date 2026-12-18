-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputWeights
public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosReferenceIndependent

/-! # Reindexing the full, thin and fat physical coefficient sums

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The complete summand bijection preserves products and
the exact source allocation, for nonnegative possibly infinite sums.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable
local instance outputCoefficientSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputCoefficientSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputCoefficientTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Reindex a nonnegative indicator sum by an equivalence of its actual
summands. No summability hypothesis is needed. -/
theorem tsum_indicator_eq_of_summandEquiv {α γ : Type*} (p : α → Prop) (q : γ → Prop)
    (e : {a // p a} ≃ {b // q b}) (w : α → ENNReal) (v : γ → ENNReal)
    (hw : ∀ a, v (e a).val = w a.val) :
    (∑' b, if q b then v b else 0) = ∑' a, if p a then w a else 0 := by
  classical
  calc
    _ = ∑' b : {b // q b}, v b.val := by
      exact (tsum_subtype (q : Set γ) v).symm
    _ = ∑' a : {a // p a}, v (e a).val := (e.tsum_eq _).symm
    _ = ∑' a : {a // p a}, w a.val := tsum_congr hw
    _ = _ := by
      exact tsum_subtype (p : Set α) w

/-- The same summand equivalence preserves any allocation test read off
from the summand data, such as the source q-mass thin/fat test. -/
theorem tsum_allocated_eq_of_summandEquiv {α γ : Type*} (p : α → Prop) (q : γ → Prop)
    (e : {a // p a} ≃ {b // q b}) (w : α → ENNReal) (v : γ → ENNReal)
    (hw : ∀ a, v (e a).val = w a.val) (r : α → Prop) (s : γ → Prop)
    (hr : ∀ a, r a.val ↔ s (e a).val) :
    (∑' b, if q b ∧ s b then v b else 0) =
      ∑' a, if p a ∧ r a then w a else 0 := by
  classical
  have h := tsum_indicator_eq_of_summandEquiv p q e
    (fun a => if r a then w a else 0) (fun b => if s b then v b else 0) (by
      intro a
      rw [hw a,← hr a])
  convert h using 1 <;> apply tsum_congr <;> intro a <;>
    split_ifs <;> simp_all

/-- Exact agreement of all three actual coefficient sums on the finite
planar output lift, with the common chart hypotheses already packaged as
derived geometric data. -/
theorem LocalityOutputChart.coefficients {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β) :
    periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P =
      mixedCoefficient (periodicSortingPlanarReference φ) β hR c.pattern ∧
    periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
      (historyThinThreshold β) hR P = mixedThinCoefficient (periodicSortingPlanarReference φ) β hR c.pattern ∧
    periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
      (historyThinThreshold β) hR P = mixedFatCoefficient (periodicSortingPlanarReference φ) β hR c.pattern := by
  classical
  let p := IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern
  let q := IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P
  let e := c.summandEquiv β hR
  let w := fun F : Finset (Finset Square) => ∏ S ∈ F,
    hmsosDefectActivity (periodicSortingPlanarReference φ) β S
  let v := fun F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) => ∏ Q ∈ F,
    periodicHmsosDefectActivity φ β Q
  have hw : ∀ F : {F // p F}, v (e F).val = w F.val := by
    intro F
    exact c.summand_weight β hR F.val F.property
  have hm (F : {F // p F}) :
      periodicMixedGoodMass φ (fun Q : (e F).val => Q.val) (historyBudget β) =
        mixedGoodMass (periodicSortingPlanarReference φ) β F.val :=
    c.summand_goodMass β hR F.val F.property
  refine ⟨?_,?_,?_⟩
  · exact tsum_indicator_eq_of_summandEquiv p q e w v hw
  · apply tsum_allocated_eq_of_summandEquiv p q e w v hw
      (fun F => historyThinThreshold β * c.pattern.card ≤ mixedGoodMass (periodicSortingPlanarReference φ) β F)
      (fun F => historyThinThreshold β * P.card ≤ periodicMixedGoodMass φ (fun Q : F => Q.val) (historyBudget β))
    intro F
    rw [hm F,c.pattern_card]
  · apply tsum_allocated_eq_of_summandEquiv p q e w v hw
      (fun F => mixedGoodMass (periodicSortingPlanarReference φ) β F < historyThinThreshold β * c.pattern.card)
      (fun F => periodicMixedGoodMass φ (fun Q : F => Q.val) (historyBudget β) < historyThinThreshold β * P.card)
    intro F
    rw [hm F,c.pattern_card]

end
end TiltedIsing.Impl.RG

