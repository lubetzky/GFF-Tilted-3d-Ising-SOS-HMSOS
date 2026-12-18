-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedPinnedOrder
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedDefectOrder
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMarkedTail
import Mathlib.Tactic

/-! # The signed pinned shell defect summed over orders

The common-grid shell comparison uses the same spatial and valence
weights as the positive bound at each order. Summation leaves the
root cell area and inverse-square period factor intact.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

open Classical in
/-- The signed shell defect has an absolutely summable pinned activity
when the incoming activity is small enough for the geometric bound. -/
theorem taylorSupportDefectSeries_pinned_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap H : ℝ} (hcap : 0 < cap) (hH : 0 ≤ H) :
    ∃ b K D : ℝ, 0 < b ∧ b ≤ cap ∧ 0 < K ∧ 0 < D ∧
      ∀ {L : ℝ} (_hL : 0 < L) {N : ℕ} (_hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (v : Finset (Fin (2*taylorJetDim N)) → ℂ) {ρ a η δ : ℝ},
        1 ≤ ρ → 0 < a → 0 < η → 0 ≤ δ →
        let ℓ := L / (2 : ℝ)^k
        let X := fun g : Fin (2*taylorJetDim N) =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
        let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
          Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
        let mass S := ENNReal.ofReal ‖v S‖ * ENNReal.ofReal
          ((2*ρ * (2 * max 1 ((taylorLiftGramBound P c0)^2)))^S.card *
            Real.exp ((2*b + b/2) * diameter S))
        (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
          (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2)) →
        let x := 4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a)
        x ≤ ENNReal.ofReal (1/2) →
        ∀ (g : Fin (2*taylorJetDim N))
          (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
            Fin (r+1) → ℝ × ℝ),
        let weight := fun S => ENNReal.ofReal (Real.exp ((b/2) * diameter S))
        let E := (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2)) *
          ENNReal.ofReal (δ*(ℓ/N)^2)
        let Y := fun r => P.taylorSupportDefectOrder c0 L N k z r v (anchor r)
        (∑' r, pinnedWeightedActivity ρ weight (Y r) g) ≤ 2 * E ∧
          pinnedWeightedActivity ρ weight (basisTsum (monomialBasis (taylorJetDim N)) Y) g ≤ 2 * E := by
  obtain ⟨b,K,D,hb,hbc,hK,hD,horder⟩ := P.taylorTupleLiftDefect_pinnedOrder_le_of_activity c0 hc hcap hH
  refine ⟨b,K,D,hb,hbc,hK,hD,?_⟩
  intro L hL N hN k z hz hℓ hm v ρ a η δ hρ ha hη hδ ℓ X diameter mass hmass x hx g anchor weight E Y
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hstep (r : ℕ) : pinnedWeightedActivity ρ weight (Y r) g ≤ E * x^r := by
    let outputWeight (S : Finset (Fin (2*taylorJetDim N))) :=
      if g ∈ S then ENNReal.ofReal (ρ^S.card) * weight S else 0
    have hs := P.sum_norm_taylorSupportDefectOrder_le c0 L N k z r v (anchor r) outputWeight
    have hp := horder hL hN k hz hℓ hm (fun S => ENNReal.ofReal ‖v S‖)
      hρ ha hη hδ hmass r g (anchor r)
    let F (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) :=
      if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor r U i ∈ (U i).image X then
        (∏ i, ENNReal.ofReal ‖v (U i)‖) * ∑ S : Finset (Fin (2*taylorJetDim N)),
          if g ∈ S then
            ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S
              (P.taylorTupleLiftDefect c0 L N k z U (anchor r U))‖ *
              Real.exp ((b/2) * diameter S)) * ENNReal.ofReal (ρ^S.card)
          else 0
      else 0
    dsimp only at hs hp
    refine le_trans ?_ (le_trans hs ?_)
    · unfold pinnedWeightedActivity
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : g ∈ S
      · rw [ite_eq_left hS, ENNReal.ofReal_mul (norm_nonneg _)]
        simp only [outputWeight, ite_eq_left hS, mul_assoc, Y]
        exact le_rfl
      · simp [hS, outputWeight]
    · calc
        _ ≤ (∑ U, F U) / ((r+1).factorial : ℝ≥0∞) := by
          apply ENNReal.div_le_div_right
          refine Finset.sum_le_sum fun U _ => ?_
          unfold F
          split_ifs with hU
          · refine mul_le_mul' le_rfl (Finset.sum_le_sum fun S _ => ?_)
            by_cases hS : g ∈ S
            · simp only [ite_eq_left hS, outputWeight, weight, ENNReal.ofReal_mul (norm_nonneg _)]
              exact le_of_eq (by ac_rfl)
            · simp [hS, outputWeight]
          · exact le_rfl
        _ ≤ _ := by
          simpa only [E, x, mul_assoc, F] using hp
  have hsum : (∑' r, pinnedWeightedActivity ρ weight (Y r) g) ≤ 2 * E := by
    calc
      _ ≤ ∑' r : ℕ, E * x^r := ENNReal.tsum_le_tsum hstep
      _ ≤ ∑' r : ℕ, E * (ENNReal.ofReal (1/2))^r :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (pow_le_pow_left' hx r)
      _ = 2 * E := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm E]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1/2),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1 : ℝ) - 1/2)]
        norm_num
  exact ⟨hsum, (pinnedWeightedActivity_basisTsum_le Y hρ0 weight g).trans hsum⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
