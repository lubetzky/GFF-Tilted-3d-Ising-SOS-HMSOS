-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedLawLimits
public import TiltedIsing.Impl.Interface.InterfacePerturbedAnnealedAverage

/-! # From the weighted-measure laws to the history-sum laws

Proposition 6.21 [`prop:interface-perturbed-conditional-locality`].  The complete law and the restricted
window law of `InterfacePerturbedConditionalLocalityStatement` are normalized measures
`Z⁻¹ • Σ weight • dirac`.  This file expresses the real mass of an event under such a measure as
the ratio of two real sums, which is the form used by the exhaustion limits of
`InterfaceMarkedLawLimits`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- The real mass of an event under a normalized weighted Dirac sum is the ratio of the real sums,
when the total weight is finite. -/
theorem interfaceWeightedDirac_real_apply {H O : Type*} [MeasurableSpace O]
    (w : H → ℝ≥0∞) (obs : H → O) (hZ : (∑' X, w X) ≠ ∞) (E : Set O) (hE : MeasurableSet E) :
    ((∑' X, w X)⁻¹ • Measure.sum fun X => w X • Measure.dirac (obs X)).real E =
      (∑' X, if obs X ∈ E then (w X).toReal else 0) / ∑' X, (w X).toReal := by
  have hw : ∀ X, w X ≠ ∞ := fun X => ne_top_of_le_ne_top hZ (ENNReal.le_tsum X)
  have hnum : (Measure.sum fun X => w X • Measure.dirac (obs X)) E =
      ∑' X, if obs X ∈ E then w X else 0 := by
    rw [Measure.sum_apply _ hE]
    refine tsum_congr fun X => ?_
    simp [Measure.dirac_apply' _ hE, Set.indicator]
  unfold Measure.real
  rw [Measure.smul_apply, hnum, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.tsum_toReal_eq hw, div_eq_inv_mul]
  congr 2
  rw [ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun X => ?_
    split_ifs <;> simp
  · intro X
    split_ifs
    · exact hw X
    · exact ENNReal.zero_ne_top

section Windows

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Grp" => Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))

/-- A window history as a complete history over the full reference patch. -/
def interfaceWindowToHistory
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ :=
  (interfaceBudgetCompatibleCollectionHistoryEquiv W S.1).1

theorem interfaceWindowToHistory_injective
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Function.Injective (interfaceWindowToHistory (φ := φ) (hφ := hφ) enlarge W) := fun _ _ h =>
  Subtype.ext ((interfaceBudgetCompatibleCollectionHistoryEquiv W).injective (Subtype.ext h))

/-- The atoms of the history of a window history are the atoms of the window history. -/
theorem interfaceWindowToHistory_atoms
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    interfaceHistoryAtoms (interfaceWindowToHistory enlarge W S) = S.1.1 := by
  have h := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv S.1)
  exact h

theorem interfaceWindowToHistory_groups
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    interfaceHistoryGroups enlarge (interfaceWindowToHistory enlarge W S) =
      interfacePerturbedRegroupedComponents S.1.1 enlarge := by
  unfold interfaceHistoryGroups
  rw [show (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      (interfaceWindowToHistory enlarge W S)
      (interfacePositiveBudget_historyFootprintsInReference _)).1 = S.1.1 from
    interfaceWindowToHistory_atoms enlarge W S]

/-- A history whose groups all have enlarged patterns inside `W` has all its old footprints inside
`W`, provided the enlargement contains the expanded patterns. -/
theorem interfaceHistory_footprintsIn_of_groups
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (h : ∀ g ∈ interfaceHistoryGroups enlarge X, mixedFamilyPattern enlarge g ⊆ W) :
    X.FootprintsIn (W : Set _) := by
  classical
  intro C q hq
  let G := interfaceBudgetIsolatedGroup X C
  have hG : G ∈ interfaceHistoryAtoms X :=
    Finset.mem_image.2 ⟨C, by unfold interfaceBudgetBaseComponents; simp, rfl⟩
  obtain ⟨g, hg, hGg⟩ := interfaceHistoryAtoms_mem_group enlarge X G hG
  have hfoot : q ∈ interfaceBudgetComponentProjectedFootprint G := by
    rw [interfaceBudgetComponentProjectedFootprint, interfaceBudgetIsolatedGroup_footprint_eq_component]
    exact hq
  exact Finset.mem_coe.2 (h g hg
    (interfacePerturbedRegrouped_oldFootprint_subset_of_enlargement enlarge hcover g G hGg hfoot))

/-- Window histories are exactly the complete histories all of whose groups have enlarged patterns
inside `W`. -/
theorem interfaceWindowToHistory_range
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    X ∈ Set.range (interfaceWindowToHistory (φ := φ) (hφ := hφ) enlarge W) ↔
      ∀ g ∈ interfaceHistoryGroups enlarge X, mixedFamilyPattern enlarge g ⊆ W := by
  constructor
  · rintro ⟨S, rfl⟩ g hg
    rw [interfaceWindowToHistory_groups] at hg
    exact S.2 g hg
  · intro h
    have hX := interfaceHistory_footprintsIn_of_groups enlarge hcover W X h
    let e := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W
    let S0 := e.symm ⟨X, hX⟩
    have hS0 : S0.1 = interfaceHistoryAtoms X := rfl
    have hwin : ∀ G ∈ interfacePerturbedRegroupedComponents S0.1 enlarge,
        mixedFamilyPattern enlarge G ⊆ W := by
      intro G hG
      rw [hS0] at hG
      exact h G hG
    refine ⟨⟨S0, hwin⟩, ?_⟩
    have := congrArg Subtype.val (e.right_inv ⟨X, hX⟩)
    exact this

/-- Summing over window histories is summing over the complete histories inside the window. -/
theorem interfaceWindowHistories_tsum
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ → α) :
    ∑' S : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
        F (interfaceWindowToHistory enlarge W S) =
      ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if (∀ g ∈ interfaceHistoryGroups enlarge X, mixedFamilyPattern enlarge g ⊆ W)
        then F X else 0 := by
  classical
  have hsupp : Function.support (fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ =>
      if (∀ g ∈ interfaceHistoryGroups enlarge X, mixedFamilyPattern enlarge g ⊆ W)
        then F X else 0) ⊆ Set.range (interfaceWindowToHistory (φ := φ) (hφ := hφ) enlarge W) := by
    intro X hX
    rw [interfaceWindowToHistory_range enlarge hcover]
    by_contra hcon
    exact hX (by simp [hcon])
  rw [← (interfaceWindowToHistory_injective (φ := φ) (hφ := hφ) enlarge W).tsum_eq hsupp]
  refine tsum_congr fun S => ?_
  have hS : ∀ g ∈ interfaceHistoryGroups enlarge (interfaceWindowToHistory enlarge W S),
      mixedFamilyPattern enlarge g ⊆ W := by
    intro g hg
    rw [interfaceWindowToHistory_groups] at hg
    exact S.2 g hg
  simp only [eq_true hS, ite_true]

end Windows

section Laws

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Finiteness of every complete-history weight sum, from the summable majorant. -/
theorem interfaceCompleteWeight_tsum_ne_top (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) ≠ ∞)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop) :
    (∑' X : InterfaceHistoryOf M,
      interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 keep X) ≠ ∞ := by
  have hm := interfaceHistoryMajorant_summable U β hbudget
  have hs : Summable (fun X : InterfaceHistoryOf M =>
      interfaceHistoryRealWeight U hn M.1 M.2 β keep X) :=
    Summable.of_nonneg_of_le (fun X => (interfaceHistoryRealWeight_pos U hn M.1 M.2 β keep X).le)
      (fun X => interfaceHistoryRealWeight_le U hn M.1 M.2 β hβ keep X) hm
  have := ENNReal.ofReal_tsum_of_nonneg
    (fun X => (interfaceHistoryRealWeight_pos U hn M.1 M.2 β keep X).le) hs
  unfold interfacePerturbedCompleteHistoryWeight interfaceHistoryRealWeight at *
  rw [← this]
  exact ENNReal.ofReal_ne_top

/-- Real mass of an event under the window law, as a ratio of sums over complete histories. -/
theorem interfaceWindowMeasure_real_apply
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hfinite : (∑' S : InterfacePerturbedWindowHistories
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
        interfacePerturbedWindowWeight U β hn M.1 M.2 keep enl W S) ≠ ∞)
    (E : Set (InterfaceObservationOf M)) :
    (interfaceWindowMeasure U β hn M keep enl W visible).real E =
      (∑' X : InterfaceHistoryOf M,
          if interfacePerturbedCompleteObservation enl visible X ∈ E then
            interfaceWindowWeight U hn M.1 M.2 β enl (fun g => mixedFamilyPattern enl g ⊆ W)
              keep X else 0) /
        ∑' X : InterfaceHistoryOf M,
          interfaceWindowWeight U hn M.1 M.2 β enl (fun g => mixedFamilyPattern enl g ⊆ W)
            keep X := by
  classical
  unfold interfaceWindowMeasure
  rw [interfaceWeightedDirac_real_apply _ _ hfinite E MeasurableSpace.measurableSet_top]
  have hwt : ∀ S : InterfacePerturbedWindowHistories
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
      (interfacePerturbedWindowWeight U β hn M.1 M.2 keep enl W S).toReal =
        interfaceHistoryRealWeight U hn M.1 M.2 β keep (interfaceWindowToHistory enl W S) := by
    intro S
    unfold interfacePerturbedWindowWeight interfaceHistoryRealWeight interfaceWindowToHistory
    exact ENNReal.toReal_ofReal (Real.exp_nonneg _)
  have hobs : ∀ S : InterfacePerturbedWindowHistories
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
      interfacePerturbedWindowObservation enl visible S =
        interfacePerturbedCompleteObservation enl visible (interfaceWindowToHistory enl W S) := by
    intro S
    unfold interfacePerturbedWindowObservation interfacePerturbedCompleteObservation
    have := interfaceWindowToHistory_groups enl W S
    unfold interfaceHistoryGroups at this
    rw [this]
  have hnum := interfaceWindowHistories_tsum enl hcover W
    (fun X : InterfaceHistoryOf M => if interfacePerturbedCompleteObservation enl visible X ∈ E then
      interfaceHistoryRealWeight U hn M.1 M.2 β keep X else 0)
  have hden := interfaceWindowHistories_tsum enl hcover W
    (fun X : InterfaceHistoryOf M => interfaceHistoryRealWeight U hn M.1 M.2 β keep X)
  congr 1
  · simp only [hwt, hobs]
    rw [hnum]
    refine tsum_congr fun X => ?_
    unfold interfaceWindowWeight
    by_cases h1 : interfacePerturbedCompleteObservation enl visible X ∈ E <;>
      by_cases h2 : (∀ g ∈ interfaceHistoryGroups enl X, mixedFamilyPattern enl g ⊆ W) <;>
      simp [h1, h2]
  · simp only [hwt]
    rw [hden]
    refine tsum_congr fun X => ?_
    unfold interfaceWindowWeight
    by_cases h2 : (∀ g ∈ interfaceHistoryGroups enl X, mixedFamilyPattern enl g ⊆ W) <;>
      simp [h2]

/-- **Quenched total-variation step, measure level** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). If the
pair-switch exceptional mass of the finite cutoffs is eventually at most `bound`, then the event
total variation between the complete conditional history law (`interfaceCompleteMeasure`) and the
window law (`interfaceWindowMeasure`, window `W`, retained labels `keep₂`) is at most
`ENNReal.ofReal bound`.  Conditional on `hmass` and the budget finiteness `hbudget`; `hcover` is
part (i) of `InterfaceWitnessEnlargementSpec`. -/
theorem interfaceEventTV_complete_window_le_of_exceptionalMass (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) ≠ ∞)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (keep₂ : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (bound : ℝ)
    (hmass : ∀ᶠ j in (atTop : Filter (Finset (Finset (Finset (InterfaceAtomOf M))) ×
        Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1)))),
      interfaceMarkedExceptionalMass U hn M.1 M.2 β enl (interfacePerturbedWindowVisible A)
        ((j.1.filter (interfaceGenuineGroup enl)).filter (fun _ => True))
        ((j.1.filter (interfaceGenuineGroup enl)).filter
          (fun g => mixedFamilyPattern enl g ⊆ W))
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
          (fun _ => True) j.2)
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1) keep₂ j.2) ≤
          bound) :
    interfaceEventTV (interfaceCompleteMeasure U β hn M enl A)
        (interfaceWindowMeasure U β hn M keep₂ enl W (interfacePerturbedWindowVisible A)) ≤
      ENNReal.ofReal bound := by
  classical
  unfold interfaceEventTV
  refine iSup_le fun E => ENNReal.ofReal_le_ofReal ?_
  have hfinC := interfaceCompleteWeight_tsum_ne_top U β hn M hβ hbudget (fun _ => True)
  have hfinW : (∑' S : InterfacePerturbedWindowHistories
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
        interfacePerturbedWindowWeight U β hn M.1 M.2 keep₂ enl W S) ≠ ∞ := by
    have h1 := interfaceWindowHistories_tsum (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) enl hcover W
      (fun X : InterfaceHistoryOf M =>
        interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 keep₂ X)
    have h2 : (∑' S : InterfacePerturbedWindowHistories
        (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
          interfacePerturbedWindowWeight U β hn M.1 M.2 keep₂ enl W S) =
        ∑' S : InterfacePerturbedWindowHistories
          (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M) enl W,
          interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 keep₂
            (interfaceWindowToHistory enl W S) := rfl
    rw [h2, h1]
    refine ne_top_of_le_ne_top (interfaceCompleteWeight_tsum_ne_top U β hn M hβ hbudget keep₂) ?_
    exact ENNReal.tsum_le_tsum fun X => by split_ifs <;> simp
  have hC : (interfaceCompleteMeasure U β hn M enl A).real E =
      (∑' X : InterfaceHistoryOf M,
          if interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A) X ∈ E
          then interfaceWindowWeight U hn M.1 M.2 β enl (fun _ => True) (fun _ => True) X
          else 0) /
        ∑' X : InterfaceHistoryOf M,
          interfaceWindowWeight U hn M.1 M.2 β enl (fun _ => True) (fun _ => True) X := by
    unfold interfaceCompleteMeasure
    rw [interfaceWeightedDirac_real_apply _ _ hfinC E MeasurableSpace.measurableSet_top]
    have hw : ∀ X : InterfaceHistoryOf M,
        (interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X).toReal =
          interfaceWindowWeight U hn M.1 M.2 β enl (fun _ => True) (fun _ => True) X := by
      intro X
      rw [interfacePerturbedCompleteHistoryWeight_toReal]
      unfold interfaceWindowWeight
      simp
    simp only [hw]
  rw [hC, interfaceWindowMeasure_real_apply U β hn M keep₂ enl hcover W
    (interfacePerturbedWindowVisible A) hfinW E]
  exact interfaceMarkedLaws_eventDifference_le U hn M.1 M.2 β hβ hbudget enl hcover
    (interfacePerturbedWindowVisible A) (fun _ => True)
    (fun g => mixedFamilyPattern enl g ⊆ W) (fun _ => True) keep₂ (fun _ _ => trivial)
    (fun _ _ => trivial) bound (hmass.mono fun j hj => by convert hj) (fun G => G ∈ E)

end Laws

end
end TiltedIsing.Impl.Interface

/-!
## Statement — weighted-measure laws as history-sum laws; quenched TV step at measure level

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (restricted kernel on the window `W`), Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]. Proof steps, not source results.

* `interfaceWeightedDirac_real_apply` (PROVEN): the real mass of a measurable event under
  `Z⁻¹ • Σ w • dirac (obs ·)` is the ratio of the real sums, when `Z < ∞`.
* `interfaceWindowToHistory`, `_injective`, `_atoms`, `_groups`, `_range`, `interfaceWindowHistories_tsum`,
  `interfaceHistory_footprintsIn_of_groups` (PROVEN): window histories are exactly the complete
  histories all of whose groups have enlarged patterns inside `W` (for the range, the hypothesis
  `hcover` of part (i) of `InterfaceWitnessEnlargementSpec`: old footprints lie in expanded
  patterns, hence in the enlarged patterns); sums over window histories are sums over complete
  histories in the window.
* `interfaceCompleteWeight_tsum_ne_top` (PROVEN, `hβ`, `hbudget`): every complete-history weight sum
  is finite, from the summable majorant of the positive budget.
* `interfaceWindowMeasure_real_apply` (PROVEN under `hcover`, window finiteness): the real mass of an
  event under `interfaceWindowMeasure` is the ratio of the sums of `interfaceWindowWeight` over
  complete histories.
* `interfaceEventTV_complete_window_le_of_exceptionalMass` (PROVEN under the named hypotheses
  `hmass`, `hbudget`, `hcover`): `interfaceEventTV (interfaceCompleteMeasure ...)
  (interfaceWindowMeasure ...) ≤ ENNReal.ofReal bound` if the pair-switch exceptional mass of the
  finite cutoffs is eventually at most `bound`. With `keep₂ :=
  interfacePerturbedRetainClosedContactInWindow ...` and `W := interfacePerturbedWindowFaces ...`
  this is the shape of clause (1) of `InterfacePerturbedConditionalLocalityQuenchedStatement` with
  the exceptional-mass estimate `hmass` (NOT proved) as its only remaining analytic input.
-/
