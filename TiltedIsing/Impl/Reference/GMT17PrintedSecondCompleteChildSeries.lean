-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPlacements
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionFibers
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionFibers
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import Mathlib.Tactic

/-! # Signed second-parent sum over the three prepared child families -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

/-- The resolved printed child choices at a fixed translated point word. -/
abbrev SecondCompletePointFiber (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :=
  {t : SecondCompleteChildIndex d × Position //
    translateResolvedWord (secondCompleteChildWord d t.1) t.2 = v}

/-- Strip the phases of the resolved fields in the child coordinates.
The phases of the original word are still in the signed normalization
weight of each projected term. -/
noncomputable def secondCompletePointCoefficient (a w z : ℝ) (d : ℕ)
    (v : Fin (2 * (d + 1)) → Leg) (t : SecondCompletePointFiber d v) : ℂ :=
  (∏ i, fermiPhase (secondCompleteChildWord d t.val.1 i).2
    (secondCompleteChildWord d t.val.1 i).1)⁻¹ * secondCompleteChildCoefficient a w z d t.val.1

/-- The complete ordered preparation after collecting the respective
placement and projection fibers. -/
noncomputable def secondCompleteProjectedKernel (a w z : ℝ) : PlaneKernel :=
  fun d v => ∑' t, secondCompletePointCoefficient a w z d v t

/-- Translating the complete prepared kernel changes only the unique
translation in each resolved child fiber. -/
theorem secondCompleteProjectedKernel_translationInvariant (a w z : ℝ) :
    PlaneTranslationInvariant (secondCompleteProjectedKernel a w z) := by
  intro d v x
  let u := translateResolvedWord v x
  have htranslate (v : Fin (2 * (d + 1)) → Leg) (y t : Position) :
      translateResolvedWord (translateResolvedWord v y) t = translateResolvedWord v (y + t) := by
    funext i
    exact Prod.ext (add_assoc _ _ _) rfl
  let E : SecondCompletePointFiber d u ≃ SecondCompletePointFiber d v := {
    toFun t := ⟨(t.val.1, t.val.2 - x), by
      rw [sub_eq_add_neg, ← htranslate, t.property]
      change translateResolvedWord (translateResolvedWord v x) (-x) = v
      rw [htranslate, add_neg_cancel]
      funext i
      exact Prod.ext (add_zero _) rfl⟩
    invFun t := ⟨(t.val.1, t.val.2 + x), by
      rw [← htranslate, t.property]⟩
    left_inv t := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
    right_inv t := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _)) }
  change (∑' t : SecondCompletePointFiber d u, secondCompletePointCoefficient a w z d u t) =
    ∑' t : SecondCompletePointFiber d v, secondCompletePointCoefficient a w z d v t
  exact (tsum_congr fun t => show secondCompletePointCoefficient a w z d u t =
    secondCompletePointCoefficient a w z d v (E t) from rfl).trans
    (E.tsum_eq (secondCompletePointCoefficient a w z d v))

private theorem secondCompletePointCoefficient_mass_eq (a w z : ℝ) (d : ℕ)
    (v : Fin (2 * (d + 1)) → Leg) :
    (∑' t, ‖secondCompletePointCoefficient a w z d v t‖ₑ) =
      secondResolvedChildMass SecondCompleteChildIndex secondCompleteChildWord
        (fun d t => ‖secondCompleteChildCoefficient a w z d t‖ₑ) d v := by
  let f (t : SecondCompleteChildIndex d × Position) := ‖secondCompleteChildCoefficient a w z d t.1‖ₑ
  have he (t : SecondCompletePointFiber d v) :
      ‖secondCompletePointCoefficient a w z d v t‖ₑ = f t.val := by
    simp only [secondCompletePointCoefficient, ← ofReal_norm, norm_mul, norm_inv, norm_prod,
      norm_fermiPhase_eq_one, Finset.prod_const_one, inv_one, one_mul, f]
  simp only [he, secondResolvedChildMass]
  let S : Set (SecondCompleteChildIndex d × Position) := {t |
    translateResolvedWord (secondCompleteChildWord d t.1) t.2 = v}
  change (∑' t : S, f t.val) = _
  rw [tsum_subtype S f]
  apply tsum_congr
  intro t
  by_cases h : t ∈ S
  · have ht : translateResolvedWord (secondCompleteChildWord d t.1) t.2 = v := h
    rw [Set.indicator_of_mem h, ite_eq_left ht]
  · have ht : translateResolvedWord (secondCompleteChildWord d t.1) t.2 ≠ v := h
    rw [Set.indicator_of_notMem h, ite_eq_right ht]

private theorem secondCompleteChildCoefficient_mass_finite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d, (∑' t, ‖secondCompleteChildCoefficient a w z d t‖ₑ) < ⊤ := by
  obtain ⟨r, hr, H⟩ := secondInheritedRemainderCoefficient_mass_finite
  refine ⟨r, hr, fun a ha w z hz d => ?_⟩
  change (∑' t : SecondBareRemainderIndex d ⊕ (SecondInheritedRemainderIndex d ⊕ PLift (d = 1)),
    ‖secondCompleteChildCoefficient a w z d t‖ₑ) < ⊤
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨H a ha z hz d, ?_⟩⟩
  · rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  · by_cases hd : d = 1
    · rw [tsum_eq_single (⟨hd⟩ : PLift (d = 1))]
      · exact enorm_lt_top
      · intro h hn
        exact (hn (Subsingleton.elim _ _)).elim
    · rw [ENNReal.tsum_eq_zero.mpr (fun h => (hd h.down).elim)]
      exact ENNReal.zero_lt_top

/-- For either readout degree the complete signed parent Wick series
commutes with summing every resolved printed child fiber. This
includes mixtures of bare children, inherited children and local
reinsertions at all parent insertion counts. -/
theorem secondCompleteProjection_parent_hasSum :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum),
        let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
          SecondCompletePointFiber (i.2.2.degree j) (secondParentInputWord i j)
        let f (u : Σ i, J i) :=
          secondOrderedWickSymbol (fun _ _ => 1) z c u.1 k *
            ∏ j, secondCompletePointCoefficient a w z (u.1.2.2.degree j)
              (secondParentInputWord u.1 j) (u.2 j)
        Summable (fun u => ‖f u‖) ∧
          HasSum f (∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z c i k) := by
  obtain ⟨r₁, hr₁, H⟩ := secondCompleteChildEnvelope_jointWickMass_finite
  obtain ⟨r₂, hr₂, HA⟩ := secondCompleteChildCoefficient_mass_finite
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w ha hw z hz d hd c k J f
  let Q := secondCompleteChildEnvelope a w z
  have hMass := H a w (ha.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)) z hz d hd
  have hF (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      (∑' t, ‖secondCompletePointCoefficient a w z m v t‖ₑ) < ⊤ := by
    rw [secondCompletePointCoefficient_mass_eq]
    exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt
      (HA a (ha.trans (min_le_right _ _)) w z hz m)
  have hQ (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      (∑' t, ‖secondCompletePointCoefficient a w z m v t‖ₑ) ≤ ‖Q m v‖ₑ := by
    have hfinite := hF m v
    rw [secondCompletePointCoefficient_mass_eq] at hfinite ⊢
    let A := secondResolvedChildMass SecondCompleteChildIndex secondCompleteChildWord
      (fun d t => ‖secondCompleteChildCoefficient a w z d t‖ₑ) m v
    change A ≤ ‖(A.toReal : ℂ)‖ₑ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfinite.ne]
  have hK (m : ℕ) (v : Fin (2 * (m + 1)) → Leg) :
      HasSum (secondCompletePointCoefficient a w z m v)
        (secondCompleteProjectedKernel a w z m v) := by
    have hs := ENNReal.summable_toReal (hF m v).ne
    simp only [toReal_enorm] at hs
    exact hs.of_norm.hasSum
  let h := secondOrderedWickSymbol_hasSum_expanded_of_jointMass _ Q z
    SecondCompletePointFiber (secondCompletePointCoefficient a w z) hK hQ hMass c k
  exact ⟨h.1, h.2.1⟩

/-- Conserving tests can be applied before summing the complete
resolved parent series. Both readout degrees have the same radius. -/
theorem secondCompleteProjection_torus_hasSum :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
        let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
          SecondCompletePointFiber (i.2.2.degree j) (secondParentInputWord i j)
        let term (u : Σ i, J i) (k : Fin (2 * (d + 1)) → Momentum) :=
          secondOrderedWickSymbol (fun _ _ => 1) z q.color u.1 k *
            ∏ j, secondCompletePointCoefficient a w z (u.1.2.2.degree j)
              (secondParentInputWord u.1 j) (u.2 j)
        HasSum (fun u => torusPairing q (term u))
          (torusPairing q (fun k => ∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color i k)) := by
  obtain ⟨r, hr, H⟩ := secondCompleteProjection_parent_hasSum
  refine ⟨r, hr, ?_⟩
  intro a w ha hw z hz d hd q J term
  let parentCount : Countable (SecondParentDatum d) := secondOrderedWickIndex_countable d
  let endpointCount : Countable BareEndpoint := bareEndpoint_countable
  let topCount (m : ℕ) : Countable (TopCanonicalPlacement m) :=
    show Countable (Σ t : (Σ s : ℕ, Fin (s + 1) → BareEndpoint), TopContourPlacement t.2 m) from
      inferInstance
  let childCount (i : SecondParentDatum d) : Countable (J i) := by
    dsimp only [J, SecondCompletePointFiber, SecondCompleteChildIndex, SecondInheritedRemainderIndex,
      SecondBareRemainderIndex]
    infer_instance
  have hcont (u : Σ i, J i) : Continuous (term u) :=
    (continuous_secondOrderedWickSymbol _ _ _ _).mul continuous_const
  have hnorm (u : Σ i, J i) (k : Fin (2 * (d + 1)) → Momentum) :
      ‖term u k‖ = ‖term u 0‖ := by
    simp only [term, norm_mul, norm_secondOrderedWickSymbol_eq_at_zero]
  have h := torusPairing_hasSum_of_norm_bound q term hcont
    (H a w ha hw z hz d hd q.color 0).1 (fun u k => (hnorm u k).le)
  have he : (fun k => ∑' u, term u k) = fun k => ∑' i : SecondParentDatum d,
      secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color i k :=
    funext fun k => (H a w ha hw z hz d hd q.color k).2.tsum_eq
  exact (congrArg (torusPairing q) he) ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
