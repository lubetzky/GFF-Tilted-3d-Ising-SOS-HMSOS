-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveBudgetNode
public import TiltedIsing.Impl.Sos.ActualLayerEnergyCorrespondence
public import TiltedIsing.Impl.Sos.SosWitnessEnergy

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

/-- Reference plaquettes with their inherited quotient identifications (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
abbrev SosExpansionPlaquette {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :=
  QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
    (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ))

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The union of the actual carried reference footprints of a history, expressed in the
bijective dot/arrow quotient carrier (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
noncomputable def sosExpansionHistoryFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Set (SosExpansionPlaquette φ hφ) :=
  ⋃ d : HistoryDefect h,
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits (historyAssignedFootprint h d)
          (historyAssignedFootprint_subset h d)

/-- The source window test is precisely containment of the carried footprint union. -/
theorem sosExpansionHistoryFootprint_subset_iff
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (W : Set (SosExpansionPlaquette φ hφ)) :
    sosExpansionHistoryFootprint h ⊆ W ↔ sosRestrictedHistoryAllowed φ hφ W h := by
  simp only [sosExpansionHistoryFootprint, Set.iUnion_subset_iff]
  constructor
  · intro hall
    constructor
    · intro a
      exact hall (Sum.inl a)
    · intro g
      exact (sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
        (historyCarriedFootprint h g) (historyCarriedFootprint_subset h g) W).mp
          (hall (Sum.inr g))
  · rintro ⟨hout, hin⟩ (a | g)
    · exact hout a
    · exact (sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
        (historyCarriedFootprint h g) (historyCarriedFootprint_subset h g) W).mpr (hin g)

/-- Nonempty histories consisting of exactly one overlap component with the prescribed
carried footprint (Proposition 3.19 [`prop:sos-positive-expansion`]). No decomposition is counted more than once. -/
abbrev SosExpansionComponentHistory (P : Set (SosExpansionPlaquette φ hφ)) :=
  {h : twoStepHistory n Θ₁ Θ₂ φ hφ //
    (historyOverlapGraph h).Connected ∧ sosExpansionHistoryFootprint h = P}

/-- The actual positive SOS coefficient: the nonnegative sum of the two-step Boltzmann
weights of single-component histories with footprint exactly `P` (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
noncomputable def sosExpansionCoefficient (t : ℝ) (P : Set (SosExpansionPlaquette φ hφ)) :
    ENNReal :=
  ∑' h : SosExpansionComponentHistory P, ENNReal.ofReal (Real.exp (-t * h.1.excess))

/-- Each coefficient is a sub-sum of the actual restricted history sum. -/
theorem sosExpansionCoefficient_le_restricted (t : ℝ)
    (P : Set (SosExpansionPlaquette φ hφ)) :
    sosExpansionCoefficient t P ≤
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ P h then
          ENNReal.ofReal (Real.exp (-t * h.excess)) else 0 := by
  unfold sosExpansionCoefficient
  apply ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => zero_le) (fun h => ?_) ENNReal.summable
  rw [if_pos ((sosExpansionHistoryFootprint_subset_iff h.1 P).mp
    (by rw [h.2.2]))]

/-- Finiteness and an exponential majorant for the actual component coefficients, with
absolute constants inherited from the two-stage history budget (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
theorem sosExpansionCoefficient_uniformBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
        sosExpansionCoefficient t P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ))) := by
  obtain ⟨C, t₀, ε, hC, hb⟩ := sosPositiveBudget_node
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ P
  apply (sosExpansionCoefficient_le_restricted t P).trans
  apply ((hb t ht).2.2.2 n Θ₁ Θ₂ φ hφ P).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (hb t ht).2.2.1 (Nat.cast_nonneg _)

/-- Integer excess of the actual history, computed by summing its isolated defects. The
energy identity below identifies this count with the frozen two-stage energy (§3.2.3 [`sec:sos-positive-expansion`]). -/
noncomputable def sosExpansionHistoryExcessNat (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ℕ :=
  ∑ d : HistoryDefect h,
    Sum.elim (fun a => axisTorusDefectExcess a.1) (fun g => axisTorusDefectExcess g.1) d

/-- The natural defect count equals the actual frozen-energy excess of the history. -/
theorem sosExpansionHistoryExcessNat_eq (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosExpansionHistoryExcessNat h : ℝ) = h.excess := by
  let p := sosTwoStepHistoryLayerEquiv φ hφ h
  have houter := sosOuterLayer_energyExcess_eq_defectSum p.1 p.2
  have hinner := sosInnerLayer_energyExcess_eq_defectSum p.1 p.2
  have hround : sosTwoStepHistoryAssemble p.1 p.2 = h :=
    (sosTwoStepHistoryLayerEquiv φ hφ).symm_apply_apply h
  rw [hround] at houter hinner
  change ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
    TiltedIsing.isingEnergy n φ.1) =
      ∑ a : HistoryOuterDefect h, (axisTorusDefectExcess a.1 : ℝ) at houter
  change ((TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
    TiltedIsing.isingEnergy n h.intermediate) =
      ∑ g : HistoryInnerDefect h, (axisTorusDefectExcess g.1 : ℝ) at hinner
  change _ = ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
    TiltedIsing.isingEnergy n φ.1) +
    ((TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
      TiltedIsing.isingEnergy n h.intermediate)
  rw [houter, hinner]
  simp [sosExpansionHistoryExcessNat, Fintype.sum_sum_type, Nat.cast_sum]

/-- A single nonempty component has at least two units of actual excess (§3.2.3 [`sec:sos-positive-expansion`]). -/
theorem sosExpansionHistoryExcessNat_ge_two
    {P : Set (SosExpansionPlaquette φ hφ)} (h : SosExpansionComponentHistory P) :
    2 ≤ sosExpansionHistoryExcessNat h.1 := by
  obtain ⟨d⟩ := h.2.1.nonempty
  let C := (historyOverlapGraph h.1).connectedComponentMk d
  have hmin := sosComponentTotalExcess_ge_two h.1 C
  have hle : sosComponentTotalExcess h.1 C ≤ h.1.excess := by
    rw [sosComponentTotalExcess_eq_sum_memberExcess]
    unfold sosComponentMemberExcessSum
    rw [← sosExpansionHistoryExcessNat_eq]
    simp only [sosExpansionHistoryExcessNat, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro x hx
    cases x with
    | inl a => simp only [sosHistoryMemberExcess, Sum.elim_inl]; split_ifs <;> simp
    | inr g => simp only [sosHistoryMemberExcess, Sum.elim_inr]; split_ifs <;> simp
  have hh : (2 : ℝ) ≤ sosExpansionHistoryExcessNat h.1 := by
    rw [sosExpansionHistoryExcessNat_eq]
    exact hmin.trans hle
  exact_mod_cast hh

end TiltedIsing.Impl.Sos

end

/-!
## Statements

### Helper for Proposition 3.19 [`prop:sos-positive-expansion`]

```lean
theorem sosExpansionCoefficient_uniformBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
        sosExpansionCoefficient t P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)))
```

* Absolute constants: `∃ C t₀` precedes the temperature, periods, reference and pattern.
* Large inverse temperature: `t₀ ≤ t`.
* Monotone periodic reference: `φ` and `hφ`, on the finite-index periodic carrier.
* Actual coefficient: `sosExpansionCoefficient` sums precisely the nonempty single-component histories with footprint `P`.
* Finiteness: the displayed finite `ENNReal.ofReal (Real.exp …)` majorant rules out `⊤`; nonnegativity is intrinsic to `ENNReal`.
* This helper does not assert locality or the hard-core expansion.

-/
