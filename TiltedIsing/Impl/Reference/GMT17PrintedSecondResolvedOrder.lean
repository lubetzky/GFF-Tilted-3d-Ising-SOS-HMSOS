-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteRelativeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import Mathlib.Tactic

/-! # Collection of a complete resolved second-shell order -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- Collect the signed child fibres independently at every insertion
count of the complete resolved parent. The repinning acts on the parent
datum and the child fibres together. -/
theorem secondResolvedOrder_eq_collectedOrder :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → ∀ d ≤ 1,
      ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        (∑' t : SecondCompleteRelativeIndex n d,
          torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) =
        ∑' i : RootedTopWord d × PlaneWickDatum (n + 1) d,
          torusPairing q (secondOrderedWickSymbol (secondCompleteProjectedKernel a w z)
            z q.color ⟨n, i⟩) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompleteRelativeTest_hasSum
  obtain ⟨r₂, hr₂, H₂⟩ := secondCompleteChildCoefficient_mass_finite
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w ha hw z hz d hd q n
  let I := RootedTopWord d × PlaneWickDatum (n + 1) d
  let J (i : I) := ∀ j : Fin (n + 1),
    SecondCompletePointFiber (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j)
  let E : SecondCompleteRelativeIndex n d ≃ Σ i : I, J i := secondCompleteParentReindex n d
  let f (t : SecondCompleteRelativeIndex n d) := torusPairing q
    (secondCompleteRelativeSymbol a w z t q.color)
  let g (i : I) (t : J i) : ℂ :=
    (∏ j, secondCompletePointCoefficient a w z (i.2.degree j)
      (secondParentInputWord ⟨n, i⟩ j) (t j)) *
        torusPairing q (secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨n, i⟩)
  have hg (t : SecondCompleteRelativeIndex n d) : f t = g (E t).1 (E t).2 := by
    let i := (E t).1
    let D : ℂ := ∏ j, secondCompletePointCoefficient a w z (i.2.degree j)
      (secondParentInputWord ⟨n, i⟩ j) ((E t).2 j)
    let S := secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨n, i⟩
    change f t = D * torusPairing q S
    refine Eq.trans ?_ (torusPairing_const_mul q D S)
    unfold f torusPairing
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with p
    let k := torusConservingMomenta q.color p
    apply congrArg (fun x => x * ∏ j, (q.packet j).density (k j))
    rw [secondCompleteRelativeSymbol_eq_rooted a w z t q.color p]
    exact mul_comm _ _
  have hs : Summable f :=
    (H₁ a w (ha.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)) z hz d hd q).summable.sigma_factor n
  have hSum : Summable (fun t : Σ i, J i => g t.1 t.2) := E.summable_iff.mp (hs.congr hg)
  have hFiber (i : I) : HasSum (g i) (torusPairing q
      (secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color ⟨n, i⟩)) := by
    let A (j : Fin (n + 1)) := secondCompletePointCoefficient a w z
      (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j)
    have hA (j : Fin (n + 1)) : Summable (fun t => ‖A j t‖) := by
      have h := H₂ a (ha.trans (min_le_right _ _)) w z hz (i.2.degree j)
      have hf : (∑' t, ‖A j t‖ₑ) < ⊤ := by
        rw [show A j = secondCompletePointCoefficient a w z (i.2.degree j)
          (secondParentInputWord ⟨n, i⟩ j) from rfl, secondCompletePointCoefficient_mass_eq]
        exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt h
      simpa only [toReal_enorm] using ENNReal.summable_toReal hf.ne
    have h := (hasSum_fin_product A hA).mul_right
      (torusPairing q (secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨n, i⟩))
    let P := ∏ j, secondCompleteProjectedKernel a w z (i.2.degree j)
      (secondParentInputWord ⟨n, i⟩ j)
    let S := secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨n, i⟩
    let F := secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color ⟨n, i⟩
    change HasSum (g i) (P * torusPairing q S) at h
    have hEq : P * torusPairing q S = torusPairing q F := by
      refine (torusPairing_const_mul q P S).symm.trans ?_
      apply congrArg (torusPairing q)
      funext k
      change P * S k = secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color ⟨n, i⟩ k
      rw [secondOrderedWickSymbol_factor (secondCompleteProjectedKernel a w z)]
      exact mul_comm _ _
    exact hEq ▸ h
  calc
    (∑' t, f t) = ∑' t : Σ i, J i, g t.1 t.2 :=
      (tsum_congr hg).trans (E.tsum_eq (fun t : Σ i, J i => g t.1 t.2))
    _ = _ := (hSum.hasSum.sigma hFiber).tsum_eq.symm

end TiltedIsing.Impl.Reference.GMT17Printed
