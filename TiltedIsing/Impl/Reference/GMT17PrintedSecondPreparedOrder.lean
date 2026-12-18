-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuadraticOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticReinsertion
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondQuadraticOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedChildMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBareOriginalMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # Signed series equality at every second-shell parent order -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private theorem secondPreparedPoint_translationInvariant (a : ℝ) :
    PlaneTranslationInvariant (planePrepared (secondIncomingPoint a)) := by
  apply secondPlanePrepared_translationInvariant_of_translationInvariant
  intro m v t
  exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a m v t)
    (planeFastContribution_top_translationInvariant a m v t)

private theorem secondResolvedAndPrepared_enorm_le :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ m v,
        let Q := secondCompleteChildEnvelope a w z + secondPreparedPointEnvelope a
        ‖secondCompleteProjectedKernel a w z m v‖ₑ ≤ ‖Q m v‖ₑ ∧
          ‖planePrepared (secondIncomingPoint a) m v‖ₑ ≤ ‖Q m v‖ₑ := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompleteChildCoefficient_mass_finite
  obtain ⟨r₂, hr₂, H₂⟩ := topRetainedPlacementMass_finite
  obtain ⟨r₃, hr₃, H₃⟩ := secondPreparedPointCoefficient_hasSum
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a ha w z hz m v Q
  have hfinite : (∑' t, ‖secondCompletePointCoefficient a w z m v t‖ₑ) < ⊤ := by
    rw [secondCompletePointCoefficient_mass_eq]
    exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt (H₁ a (ha.trans (min_le_left _ _)) w z hz m)
  have hM : ‖secondCompleteProjectedKernel a w z m v‖ₑ ≤ ‖secondCompleteChildEnvelope a w z m v‖ₑ := by
    rw [secondCompleteChildEnvelope_enorm_of_finite a w z m v hfinite]
    exact enorm_tsum_le_tsum_enorm
  have hV := H₂ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)) m v
  have hS := H₃ a ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)) m v
  have hP : ‖planePrepared (secondIncomingPoint a) m v‖ₑ ≤ ‖secondPreparedPointEnvelope a m v‖ₑ := by
    have hm := secondPreparedEnvelope_enorm a m v hV
    rw [← secondPreparedPointCoefficient_enorm] at hm
    have hE : ‖secondPreparedPointEnvelope a m v‖ₑ = ∑' t, ‖secondPreparedPointCoefficient a m v t‖ₑ :=
      (congrArg (fun K : PlaneKernel => ‖K m v‖ₑ) (secondPreparedPointEnvelope_eq a)).trans hm
    rw [hE, ← hS.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  have hQ : ‖Q m v‖ₑ = ‖secondCompleteChildEnvelope a w z m v‖ₑ +
      ‖secondPreparedPointEnvelope a m v‖ₑ := by
    simp only [Q, Pi.add_apply, secondCompleteChildEnvelope, secondPreparedPointEnvelope,
      ← Complex.ofReal_add, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [hQ]
  exact ⟨hM.trans le_self_add, hP.trans le_add_self⟩

/-- The resolved tested order equals the native prepared tested order.
The quadratic rows use the signed mixed-colour cancellation. At positive
degree the joint relative parent absorbs the signed average, and the
normalized local endpoint cancels the collapsed quartics. -/
theorem secondResolvedOrder_eq_preparedOrder :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        (∑' t : SecondCompleteRelativeIndex n d,
          torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) =
          ∑' i : RootedTopWord d × PlaneWickDatum (n + 1) d,
            torusPairing q (secondOrderedWickSymbol (planePrepared (secondIncomingPoint a))
              z q.color ⟨n, i⟩) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondResolvedOrder_eq_quadraticPreparedOrder
  obtain ⟨r₂, hr₂, H₂⟩ := secondCompleteProjectedKernel_signedAverage_quartic_eq_prepared
  obtain ⟨r₃, hr₃, H₃⟩ := secondCompleteProjectedKernel_signedAverage_high_eq_prepared
  obtain ⟨r₄, hr₄, H₄⟩ := secondMixedChildEnvelope_wickMass_finite
  obtain ⟨r₅, hr₅, H₅⟩ := secondResolvedAndPrepared_enorm_le
  let r := min (min r₁ r₂) (min r₃ (min r₄ r₅))
  refine ⟨r, lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (lt_min hr₄ hr₅)), ?_⟩
  intro a w ha hw z hz hZ hW d hd q n
  have ha₁ := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hw₁ := (hw.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha₂ := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha₃ := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₄ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hw₄ := ((hw.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₅ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let K := planePrepared (secondIncomingPoint a)
  let P : PlaneKernel := fun m v => if m = 0 then K m v else secondCompleteProjectedKernel a w z m v
  let Q := secondCompleteChildEnvelope a w z + secondPreparedPointEnvelope a
  have hK : PlaneTranslationInvariant K := secondPreparedPoint_translationInvariant a
  have hP : PlaneTranslationInvariant P := by
    intro m v t
    by_cases hm : m = 0
    · simpa only [P, hm, ite_true] using hK m v t
    · simpa only [P, hm, ite_false] using secondCompleteProjectedKernel_translationInvariant a w z m v t
  have hmass := H₄ a w ha₄ hw₄ z hz n d hd
  have hsmall := H₅ a ha₅ w z hz
  have hPsmall (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) : ‖P m v‖ₑ ≤ ‖Q m v‖ₑ := by
    unfold P
    split
    · exact (hsmall m v).2
    · exact (hsmall m v).1
  have hsumP := secondMixedRelativeTest_summable_of_wickMass
    (fun _ : Fin (n + 1) => P) Q z q (fun _ => hP) (fun _ => hPsmall) hmass
  have hsumK := secondMixedRelativeTest_summable_of_wickMass
    (fun _ : Fin (n + 1) => K) Q z q (fun _ => hK) (fun _ m v => (hsmall m v).2) hmass
  have havg (m : ℕ) (v : RootedTopWord m) : K m v.val = secondSignedChildAverage P m v.val := by
    rcases m with _ | _ | m
    · simp only [secondSignedChildAverage, P, ite_true]
    · simpa only [secondSignedChildAverage, P, K, Nat.zero_add, Nat.one_ne_zero, ite_false] using
        (H₂ a ha₂ w z hz hZ hW v).symm
    · have hm : m + 2 ≠ 0 := by omega
      simpa only [secondSignedChildAverage, P, K, hm, ite_false] using (H₃ a ha₃ w z hz hZ m v).symm
  exact (H₁ a w ha₁ hw₁ z hz hZ d hd q n).trans
    ((secondMixedRelativeTest_tsum_const P hP z q).symm.trans
      ((secondMixedRelativeTest_tsum_eq_of_signedAverage _ _ z (hz.trans_lt (by norm_num))
        q hsumP hsumK (fun _ => havg)).trans (secondMixedRelativeTest_tsum_const K hK z q)))

end TiltedIsing.Impl.Reference.GMT17Printed
