-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetStatement
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetExpansion
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetVerticalHistoryBound
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetThirdStageHistoryBound
public import TiltedIsing.Impl.Sos.ActualLayerQuotientInverse

/-! # Interface positive-budget consequences

The weighted history expansion and the one-way map from actual vertical histories into the
physical quotient gas give the replacement-patch upper bound. The extra gas states only add
nonnegative terms (the proof of Proposition 3.25 [`prop:interface-positive-budget`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}

/-- The coefficient sum is bounded by the sum over actual lower histories with their physical
first-fiber gas. This is the one-way upper-bound use of the quotient encoding. -/
theorem interfacePositiveBudgetComponentSum_le_actualHistoryGas
    (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
      interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W := by
  rw [interfacePositiveBudgetComponentSum_sigmaExpansion]
  unfold interfaceLowerHistoryThirdStageSum
  apply ENNReal.tsum_le_tsum
  intro L
  exact mul_le_mul_of_nonneg_left
    (interfacePositiveBudgetLowerFiber_verticalWeight_le_physicalFirstBudgetSum
      (φ := φ) (hφ := hφ) t W L) bot_le

/-- The complete-history sum over the unbounded fiber is the collection sum on the full
physical reference patch. -/
theorem interfacePositiveBudgetFullFiberZ_eq_componentSum
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) :
    interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) := by
  unfold interfacePositiveBudgetFullFiberZ
  change (∑' X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ),
        interfacePositiveBudgetHistoryWeight t X.1) = _
  exact (interfacePositiveBudgetComponentSum_eq_historySum (φ := φ) (hφ := hφ)
    (t := t) (W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)).symm

/-- The empty complete history contributes one to the unbounded fiber partition sum. -/
theorem interfacePositiveBudgetFullFiberZ_ge_one
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) :
    1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ := by
  classical
  let H := interfacePositiveBudgetEmptyHistory φ hφ
  let X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ :=
    ⟨H, interfacePositiveBudget_historyFootprintsInReference H⟩
  have hsingle := ENNReal.le_tsum
    (f := fun Y : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ =>
      ENNReal.ofReal (Real.exp (-t * Y.1.excess))) X
  have hweight : ENNReal.ofReal (Real.exp (-t * X.1.excess)) = 1 := by
    rw [interfacePositiveBudgetEmptyHistory_excess]
    simp
  unfold interfacePositiveBudgetFullFiberZ at hsingle
  rw [hweight] at hsingle
  exact hsingle

/-! ## `prop:interface-positive-budget#replacement-patch-bound`

```lean
def InterfaceReplacementPatchBoundStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∀ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        (interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).Finite ∧
        ((interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).ncard : ℝ) =
          (W.card : ℝ) + h.1.excess ∧
        ∀ D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          φ.1 (W : Set _),
          thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceLowerHistoryReference h.1) (D : Set _) ⊆
              interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)) ∧
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))
```

* The quantifiers and geometric clauses are exactly the declaration
  `InterfaceReplacementPatchBoundStatement` in `InterfacePositiveBudgetStatement.lean`.
* The final coefficient inequality follows from the actual-history gas comparison and the
  uniform third-stage history bound, with the same `C,t₀` before all references and patches.
* The replacement-patch area and support-containment fields are supplied by
  `interfaceReplacementPatchBound_geometry`.
-/
/-- `prop:interface-positive-budget#replacement-patch-bound`, with constants uniform in the
reference, periods, and finite patch. -/
theorem interfacePositiveBudget_replacementPatch_bound :
    InterfaceReplacementPatchBoundStatement := by
  obtain ⟨C, t₀, hC, hbound⟩ := interfaceLowerHistoryThirdStageSum_uniformBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W hWφ
  refine ⟨?_, ?_⟩
  · intro h
    exact interfaceReplacementPatchBound_geometry W hWφ h
  · calc
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
          interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W :=
        interfacePositiveBudgetComponentSum_le_actualHistoryGas t W
      _ ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) :=
        hbound t ht n Θ₁ Θ₂ φ hφ W hWφ

/-! ## `eq:interface-positive-budget`

```lean
def InterfacePositiveBudgetStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))
```

* The source quantifiers occur in the same order in `InterfacePositiveBudgetStatement`.
* The shared constants and threshold are those of the replacement-patch bound above.
* The coefficient inequality is the last field of that bound.
-/
/-- `eq:interface-positive-budget`, retaining the uniform constants of the history estimate. -/
theorem interfacePositiveBudget_statement : InterfacePositiveBudgetStatement := by
  obtain ⟨C, t₀, hC, hbound⟩ := interfaceLowerHistoryThirdStageSum_uniformBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W hWφ
  calc
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W :=
      interfacePositiveBudgetComponentSum_le_actualHistoryGas t W
    _ ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) :=
      hbound t ht n Θ₁ Θ₂ φ hφ W hWφ

/-- The full unbounded partition sum inherits the area bound from the coefficient estimate on the
entire quotient-face patch. -/
theorem interfacePositiveBudgetFullFiberZ_le_of_component_bound
    {n Θ₁ Θ₂ : ℕ+} (C t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1)
    (hbound : (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card))) :
    interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
      ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
        (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) := by
  have hcard : ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card : ℝ) =
      ((interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ),
      interfacePositiveBudgetReferencePatch_coe]
  calc
    interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) :=
      interfacePositiveBudgetFullFiberZ_eq_componentSum t φ hφ
    _ ≤ ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card)) := hbound
    _ = ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
        (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) := by
      congr 2
      rw [hcard]

/-- The unbounded fiber has the source's empty-history lower bound, finite-area upper bound,
and cutoff-law total-variation limit, uniformly with the same coefficient-budget constants. -/
theorem interfacePositiveBudget_unboundedFiber_bounds :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
        interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
            (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
        Filter.Tendsto (fun J : ℕ =>
          interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
          Filter.atTop (nhds 0) := by
  obtain ⟨C, t₀, hC, hbudget⟩ := interfacePositiveBudget_statement
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  have hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    rw [interfacePositiveBudgetReferencePatch_coe]
  have hpatch := hbudget t ht n Θ₁ Θ₂ φ hφ W hW
  have hup := interfacePositiveBudgetFullFiberZ_le_of_component_bound C t φ hφ hpatch
  have hfinite : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  exact ⟨interfacePositiveBudgetFullFiberZ_ge_one t φ hφ, hup,
    interfacePositiveBudgetCutoffTV_tendsto_zero hφ t hfinite⟩

end
end TiltedIsing.Impl.Interface

end
