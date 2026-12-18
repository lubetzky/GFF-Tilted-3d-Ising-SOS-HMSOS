-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectBudget
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarLog
import Mathlib.Tactic

/-! # Coordinatewise convergence of the common-grid planar logarithm

Pinned bounds control all nonempty supports. The empty coordinate
uses the separate vacuum series, since no generator can pin it.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

private theorem summable_coord_of_pinnedSeries {d : ℕ} (Y : ℕ → Algebra d)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (weight : Finset (Fin (2*d)) → ℝ≥0∞)
    {S : Finset (Fin (2*d))} (hS : S.Nonempty) (hweight : 1 ≤ weight S)
    (hY : ∀ g, (∑' r, pinnedWeightedActivity ρ weight (Y r) g) ≠ ⊤) :
    Summable fun r => ‖(monomialBasis d).coord S (Y r)‖ := by
  classical
  obtain ⟨g, hg⟩ := hS
  let v r := ‖(monomialBasis d).coord S (Y r)‖
  have hterm (r : ℕ) : ENNReal.ofReal (v r) ≤ pinnedWeightedActivity ρ weight (Y r) g := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ S))
    rw [ite_eq_left hg, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    refine le_mul_of_one_le_right' (one_le_mul ?_ hweight)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hsum : (∑' r, ENNReal.ofReal (v r)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hY g) (ENNReal.tsum_le_tsum hterm)
  simpa only [v, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hsum

open Classical in
/-- The common-grid planar shell logarithm converges absolutely when
the torus series and vacuum defect do, and the nonempty signed defect
has a finite pinned majorant. Its difference from the torus logarithm
inherits that same pinned bound. -/
theorem planarLog_activity_le_of_defectSeries
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card)
    (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
      Fin (r+1) → ℝ × ℝ)
    (hanchor : ∀ r U i, (U i).Nonempty → anchor r U i ∈ (U i).image (fun g =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (weight : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞)
    (hweight : ∀ S, 1 ≤ weight S) {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    let b := monomialBasis (taylorJetDim N)
    let C := P.normalizedTaylorJetCov c0 L N k z
    let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r Y (anchor r)
    let D := fun r => P.taylorSupportDefectOrder c0 L N k z r (b.repr Y) (anchor r)
    (∀ S, Summable fun r => ‖b.coord S (siteLogCoefficient C Y r)‖) →
    (Summable fun r => ‖b.coord ∅ (D r)‖) →
    (∀ g, (∑' r, pinnedWeightedActivity ρ weight (D r) g) ≤ A) →
    (∀ S, Summable fun r => ‖b.coord S (Q r)‖) ∧
      ∀ g, pinnedWeightedActivity ρ weight (siteLogSum C Y - basisTsum b Q) g ≤ A := by
  intro b C Q D htorus hvac hpinned
  have hd S : Summable fun r => ‖b.coord S (D r)‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · simpa only [h] using hvac
    · exact summable_coord_of_pinnedSeries D hρ weight h (hweight S)
        (fun g => ne_top_of_le_ne_top hA (hpinned g))
  obtain ⟨hq, hdef⟩ := P.siteLogSum_sub_taylorSupportPlanarSum_eq_of_summable c0 L N k z Y
    hY anchor hanchor htorus hd
  refine ⟨hq, fun g => ?_⟩
  change siteLogSum C Y - basisTsum b Q = basisTsum b D at hdef
  rw [hdef]
  exact (pinnedWeightedActivity_basisTsum_le D (zero_le_one.trans hρ) weight g).trans (hpinned g)

end TiltedIsing.Impl.Reference.GMT20Parameters
