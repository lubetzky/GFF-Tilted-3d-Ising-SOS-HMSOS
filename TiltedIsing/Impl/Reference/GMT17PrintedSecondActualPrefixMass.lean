-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteRelativeTest
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondActualPrefix
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondActualPrefix
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # The resolved parent interval on the measured printed prefix -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

private theorem topFastEll_norm_le_of_rootedMass (a : ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : (∑' w : RootedTopWord 1, ‖planeFastContribution 0 (planeBare a) 1 w.val‖ₑ) ≤
      ENNReal.ofReal r) :
    ‖planeEll (planeFastContribution 0 (planeBare a))‖ ≤ 24 * r := by
  let K := planeFastContribution 0 (planeBare a)
  let f (σ : Equiv.Perm (Fin 4)) (x : Position × Position × Position) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * K 1 (quarticRootedWord σ x).val *
      ∏ i, fermiPhase (localizedQuarticWord x.1 x.2.1 x.2.2 σ i).2
        (localizedQuarticWord x.1 x.2.1 x.2.2 σ i).1
  have hf (x : Position × Position × Position) :
      planeQuarticTerm K x = ∑ σ, f σ x := by
    unfold planeQuarticTerm f quarticRootedWord
    rfl
  have hn (σ : Equiv.Perm (Fin 4)) (x : Position × Position × Position) :
      ‖f σ x‖ₑ = ‖K 1 (quarticRootedWord σ x).val‖ₑ := by
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [f, ← ofReal_norm, norm_mul, norm_prod, hsign, norm_fermiPhase_eq_one,
      Finset.prod_const_one, one_mul, mul_one]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 24 * r)).mp
  rw [ofReal_norm]
  calc
    _ ≤ ∑' x, ‖planeQuarticTerm K x‖ₑ := enorm_tsum_le_tsum_enorm
    _ ≤ ∑' x, ∑ σ, ‖K 1 (quarticRootedWord σ x).val‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro x
      rw [hf, ← show (∑ σ, ‖f σ x‖ₑ) = _ from Finset.sum_congr rfl (fun σ _ => hn σ x)]
      exact enorm_sum_le _ _
    _ = ∑ σ, ∑' x, ‖K 1 (quarticRootedWord σ x).val‖ₑ :=
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), ENNReal.ofReal r := Finset.sum_le_sum fun σ _ =>
      (ENNReal.tsum_comp_le_tsum_of_injective (quarticRootedWord_injective σ) _).trans h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [ENNReal.ofReal_mul]

/-- The generated incoming normalized quartic is linear in the bare
quartic on a common radius. This pays the local endpoint mass when
the resolved fast parent is applied to the measured printed prefix. -/
theorem secondIncomingPoint_normalizedQuartic_le :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ‖planeRatio (secondIncomingPoint a)‖ ≤ 1 / 2 ∧
      ‖planeNormalizedQuartic (secondIncomingPoint a)‖ ≤ C * |bareCoordinate a| := by
  obtain ⟨r₁, C, hr₁, hC, H⟩ := topFastKernel_weighted_mass_le 1 le_rfl 0
  obtain ⟨r₂, hr₂, HS⟩ := planeFastContribution_top_readoutsSummable
  obtain ⟨r₃, _, hr₃, _, HR⟩ := secondPreparedKernel_pinned_support_mass_le 1 le_rfl 0
  refine ⟨min r₁ (min r₂ r₃), 4 * (1 + 24 * C), lt_min hr₁ (lt_min hr₂ hr₃), by positivity, ?_⟩
  intro a ha
  have ha₁ := ha.trans (min_le_left _ _)
  have ha₂ := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ := (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
  let P := secondIncomingPoint a
  let v := |bareCoordinate a|
  let z := planeRatio P
  have hz : ‖z‖ ≤ 1 / 2 := (HR a ha₃).1
  refine ⟨hz, ?_⟩
  have hmass (d : ℕ) : (∑' w : RootedTopWord d, ‖planeFastContribution 0 (planeBare a) d w.val‖ₑ) ≤
      ENNReal.ofReal (C * v) := by
    have hg := H a ha₁
    simp only [one_pow, pow_zero, mul_one, ENNReal.ofReal_one, one_mul] at hg
    exact (ENNReal.le_tsum d).trans hg
  have he := topFastEll_norm_le_of_rootedMass a (C * v) (by positivity) (hmass 1)
  have hP : ‖planeEll P‖ ≤ (1 + 24 * C) * v := by
    change ‖planeEll (secondIncomingPoint a)‖ ≤ _
    rw [secondIncomingPoint_ell_of_summable (HS a ha₂)]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [v] at he ⊢
    linarith only [he]
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith only [h, hz]
  have hpos : 0 < ‖1 + z‖ ^ 2 := by positivity
  have hpw : (1 / 4 : ℝ) ≤ ‖1 + z‖ ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hhalf 2
  rw [planeNormalizedQuartic, norm_div, norm_pow]
  apply (div_le_iff₀ hpos).mpr
  refine hP.trans ?_
  calc
    _ = (4 * (1 + 24 * C) * v) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpw (by positivity)

/-- The complete resolved parent series is summable at the measured
incoming ratio and local quartic of the actual second printed step. -/
theorem Functional.HasPrintedTrajectory.second_completeRelativeTest :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ w : ℕ → ℝ, Functional.HasPrintedTrajectory a w →
      ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
        (z₁ : ℂ) = planeRatio (secondIncomingPoint a) ∧
        (w 1 : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) ∧
        (∀ d q, HasSum (fun τ : ShellTree 1 =>
          Functional.treeValue a 1 ![(bareCoordinate a, 0), (w 1, z₁)] d (Sum.inr τ) q)
          (U d q - localQuartic 2 (w 1) d q)) ∧
        Jets 2 U ell₂ z₂ ∧
        ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
          HasSum (fun t : Σ s : ℕ, SecondCompleteRelativeIndex s d =>
            torusPairing q (secondCompleteRelativeSymbol a (w 1) z₁ t.2 q.color))
            (torusPairing q (fun k => ∑' i : SecondParentDatum d,
              secondOrderedWickSymbol (secondCompleteProjectedKernel a (w 1) z₁) z₁ q.color i k)) := by
  obtain ⟨r₁, hr₁, HP⟩ := Functional.HasPrintedTrajectory.second_point_prefix
  obtain ⟨r₂, C, hr₂, hC, HS⟩ := secondIncomingPoint_normalizedQuartic_le
  obtain ⟨r₃, hr₃, HT⟩ := secondCompleteRelativeTest_hasSum
  let r := min r₁ (min r₂ (min r₃ (r₃ / C)))
  refine ⟨r, lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (div_pos hr₃ hC))), ?_⟩
  intro a ha w h
  have ha₁ := ha.trans (min_le_left _ _)
  have ha' := ha.trans (min_le_right _ _)
  have ha₂ := ha'.trans (min_le_left _ _)
  have ha'' := ha'.trans (min_le_right _ _)
  obtain ⟨U, z₁, ell₂, z₂, hz₁, hhalf, hw₁, hTrees, hJets, _, _⟩ := HP a ha₁ w h
  have hw : |w 1| ≤ r₃ := by
    have hnorm := (HS a ha₂).2
    rw [← hw₁, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp (ha''.trans (min_le_right _ _)))
  exact ⟨U, z₁, ell₂, z₂, hz₁, hw₁, hTrees, hJets,
    HT a (w 1) (ha''.trans (min_le_left _ _)) hw z₁ hhalf⟩

end TiltedIsing.Impl.Reference.GMT17Printed
