-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedParentTest
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedChildMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # Mixed quadratic cancellation during the second preparation replacement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- At an intermediate stage of replacing the resolved second-shell
preparation by the native point preparation, a mixed quadratic child
still has zero tested fast sum. Each of the other children can be in
either preparation. The complete parent uses (6.58), p. 58. -/
theorem secondMixedRelativeTest_actual_summable_and_mixedChild_zero :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → ∀ d ≤ 1,
      ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ) (prepared : Fin (n + 2) → ℕ → Bool),
        let K : Fin (n + 2) → PlaneKernel := fun i m v =>
          if prepared i m then planePrepared (secondIncomingPoint a) m v
          else secondCompleteProjectedKernel a w z m v
        Summable (secondMixedRelativeTest K z q) ∧
          ∀ j : Fin (n + 2),
            HasSum (fun A : {A : SecondParentRelativeDatum (n + 1) d // MixedQuadraticChild (A.1 j)} =>
              secondMixedRelativeTest K z q A.val) 0 := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondMixedChildEnvelope_wickMass_finite
  obtain ⟨r₂, hr₂, H₂⟩ := secondCompleteChildCoefficient_mass_finite
  obtain ⟨r₃, hr₃, H₃⟩ := secondPreparedPointCoefficient_hasSum
  obtain ⟨r₄, hr₄, H₄⟩ := topRetainedPlacementMass_finite
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄), ?_⟩
  intro a w ha hw z hz d hd q n prepared K
  let Q := secondCompleteChildEnvelope a w z + secondPreparedPointEnvelope a
  have hz₀ : |z| ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hZ : 0 < 1 + z := by linarith only [(abs_le.mp hz₀).1]
  have hD : dressingDefined 1 z := fun k _ =>
    (dressedDenominator_pos_of_positive_divisor hZ k).ne'
  have hT (i : Fin (n + 2)) : PlaneTranslationInvariant (K i) := by
    have hP : PlaneTranslationInvariant (planePrepared (secondIncomingPoint a)) := by
      apply secondPlanePrepared_translationInvariant_of_translationInvariant
      intro m v t
      exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a m v t)
        (planeFastContribution_top_translationInvariant a m v t)
    intro m v t
    by_cases h : prepared i m = true
    · simpa only [K, h, if_true] using hP m v t
    · simpa only [K, h, Bool.false_eq_true, if_false] using
        secondCompleteProjectedKernel_translationInvariant a w z m v t
  have hM (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      ‖secondCompleteProjectedKernel a w z m v‖ₑ ≤ ‖secondCompleteChildEnvelope a w z m v‖ₑ := by
    let T := ∑' t, ‖secondCompletePointCoefficient a w z m v t‖ₑ
    have hfinite : T < ⊤ := by
      rw [show T = _ from secondCompletePointCoefficient_mass_eq a w z m v]
      exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt
        (H₂ a ((ha.trans (min_le_left _ _)).trans (min_le_right _ _)) w z hz m)
    have hT : ‖secondCompleteChildEnvelope a w z m v‖ₑ = T := by
      change ‖(((secondResolvedChildMass SecondCompleteChildIndex secondCompleteChildWord
        (fun d t => ‖secondCompleteChildCoefficient a w z d t‖ₑ) m v).toReal : ℝ) : ℂ)‖ₑ = T
      rw [← secondCompletePointCoefficient_mass_eq, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite.ne]
    rw [hT]
    exact enorm_tsum_le_tsum_enorm
  have hP (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      ‖planePrepared (secondIncomingPoint a) m v‖ₑ ≤ ‖secondPreparedPointEnvelope a m v‖ₑ := by
    have hV := H₄ a ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)) m v
    have hS := H₃ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)) m v
    have hE : ‖secondPreparedPointEnvelope a m v‖ₑ =
        ∑' p, ‖secondPreparedPointCoefficient a m v p‖ₑ := by
      have hfin := secondPreparedEnvelope_enorm a m v hV
      rw [← secondPreparedPointCoefficient_enorm] at hfin
      exact (congrArg (fun K : PlaneKernel => ‖K m v‖ₑ) (secondPreparedPointEnvelope_eq a)).trans hfin
    rw [hE, ← hS.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  have hQ (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) : ‖Q m v‖ₑ =
      ‖secondCompleteChildEnvelope a w z m v‖ₑ + ‖secondPreparedPointEnvelope a m v‖ₑ := by
    simp only [Q, Pi.add_apply, secondCompleteChildEnvelope, secondPreparedPointEnvelope,
      ← Complex.ofReal_add, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have hK (i : Fin (n + 2)) (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      ‖K i m v‖ₑ ≤ ‖Q m v‖ₑ := by
    rw [hQ]
    unfold K
    split
    · exact (hP m v).trans le_add_self
    · exact (hM m v).trans le_self_add
  have hMass := H₁ a w ((ha.trans (min_le_left _ _)).trans (min_le_left _ _))
    ((hw.trans (min_le_left _ _)).trans (min_le_left _ _)) z hz (n + 1) d hd
  exact ⟨secondMixedRelativeTest_summable_of_wickMass K Q z q hT hK hMass,
    fun j => secondMixedRelativeTest_mixedChild_hasSum_zero_of_wickMass K Q z hD hZ.ne'
      (hz.trans_lt (by norm_num)) q j hT hK hMass⟩

end TiltedIsing.Impl.Reference.GMT17Printed
