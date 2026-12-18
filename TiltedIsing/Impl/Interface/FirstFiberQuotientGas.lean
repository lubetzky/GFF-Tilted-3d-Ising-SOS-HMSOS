-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberNoVerticalPeriod
public import TiltedIsing.Impl.Interface.FirstFiberHistoryReference
public import TiltedIsing.Impl.Tetris.QuotientOneStepNode

/-! # Quotient one-step application to interface vertical fibers

See the proof of Proposition 3.23 [`prop:interface-first-fiber`]. The gas is stated by insertion and unique isolated
configuration reconstruction, together with exact excess additivity.
The modification predicate retains prescribed column charges and
no-bubble. No coordinate monotonicity is imposed on configurations.
All supports are allowed, including the full transverse quotient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- Exact configuration gas above a fixed SOS reference (the proof of Proposition 3.23 [`prop:interface-first-fiber`]).
Insertion and unique decomposition use actual configurations rather than
counts or a freely labelled family. Excesses add over separated pieces. -/
def InterfaceVerticalGas (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) : Prop :=
  (∀ (k : ℕ) (D : Fin k → Set (TransverseQuotientSites Q))
      (I : Fin k → Cube → Bool), QuotientPairwiseSeparatedSupports Q D →
      (∀ i, IsQuotientModification Q (I i) S (D i)) →
      IsQuotientModification Q (combineQuotientPatches Q S D I) S (⋃ i, D i) ∧
        AdmissibleOneStep (combineQuotientPatches Q S D I) ∧
        quotientPreimageExcessOn Q (combineQuotientPatches Q S D I) (⋃ i, D i) =
          ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
  (∀ (k : ℕ) (D : Fin k → Set (TransverseQuotientSites Q))
      (σ : Cube → Bool), QuotientPairwiseSeparatedSupports Q D →
      IsQuotientModification Q σ S (⋃ i, D i) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) S (D i) ∧ AdmissibleOneStep (I i)) ∧
          combineQuotientPatches Q S D I = σ)

/-- The quotient gas application needs no coordinate monotonicity. -/
theorem interfaceVerticalGas (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) : InterfaceVerticalGas Q S := by
  constructor
  · intro k D I hsep hI
    obtain ⟨hp,ha⟩ := quotient_insertion_full_admissibility Q S D I hsep hI
    exact ⟨hp,ha,quotientPreimageExcessOn_add Q S D I hsep
      (fun i => (hI i).2.2.2)⟩
  · intro k D σ hsep hσ
    exact quotient_unique_decomposition_full_admissibility Q S D σ hsep hσ

/-- `prop:interface-first-fiber#quotient-gas`, the proof of Proposition 3.23 [`prop:interface-first-fiber`].
Absolute thresholds precede every physical period and SOS reference.
Enumeration uses the actual reference arrows. The last clause is the
actual normalized configuration-fiber total-variation limit. -/
theorem interfaceFirstFiber_quotientGas :
    ∃ βₐ β₀ : ℝ, ∀ (n Θ₁ Θ₂ : ℕ+)
      (S : QuotientPeriodicHeight (tiltedTorusQuotientCarrier n Θ₁ Θ₂)),
    let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
    (∀ γ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ →
      γ.1 = 0 → γ.2.1 = 0 → γ = 0) ∧
    InterfaceVerticalGas Q S ∧
    (∀ (D : Finset (TransverseQuotientSites Q)) (E : ℕ), 2 * D.card ≤ E →
      Nat.card (QuotientDefectPreimages Q S (D : Set _) E) ≤
        2 ^ (53 * E) * Nat.choose
          (2 * quotientReferenceArrowCount Q S D + 16 * E) (16 * E)) ∧
    (∀ (β : ℝ) (D : Finset (TransverseQuotientSites Q)), βₐ ≤ β →
      quotientDefectActivity β Q S (D : Set _) ≤
        ENNReal.ofReal (2 * Real.exp (2 * Real.exp (-β / 64) *
          (quotientReferenceArrowCount Q S D : ℝ) - β * D.card))) ∧
    (∀ β : ℝ, β₀ ≤ β →
      (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q S)
          ((quotientOneStepFiber_cutoffs Q S).sets J) =
        quotientOmittedMass (quotientFiberBoltzmannWeight β Q S)
          ((quotientOneStepFiber_cutoffs Q S).sets J)) ∧
      Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q S)
        ((quotientOneStepFiber_cutoffs Q S).sets J)) atTop (𝓝 0)) := by
  obtain ⟨βₐ,ha⟩ := quotientOneStep_estimates_node.2.2.2.1
  obtain ⟨β₀,hlim⟩ := quotientOneStep_truncation_tv_node
  refine ⟨βₐ,β₀,?_⟩
  intro n Θ₁ Θ₂ S
  exact ⟨interfaceFirstFiber_noVerticalPeriod n Θ₁ Θ₂,
    interfaceVerticalGas _ S,quotientOneStep_estimates_node.2.1 _ S,
    fun β D hβ => ha β _ S D hβ,fun β hβ => hlim β _ S hβ⟩

end TiltedIsing.Impl.Interface

/-!
## `prop:interface-first-fiber#quotient-gas`

```lean
theorem interfaceFirstFiber_quotientGas :
    ∃ βₐ β₀ : ℝ, ∀ (n Θ₁ Θ₂ : ℕ+)
      (S : QuotientPeriodicHeight (tiltedTorusQuotientCarrier n Θ₁ Θ₂)),
    let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
    (∀ γ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ →
      γ.1 = 0 → γ.2.1 = 0 → γ = 0) ∧
    InterfaceVerticalGas Q S ∧
    (∀ (D : Finset (TransverseQuotientSites Q)) (E : ℕ), 2 * D.card ≤ E →
      Nat.card (QuotientDefectPreimages Q S (D : Set _) E) ≤
        2 ^ (53 * E) * Nat.choose
          (2 * quotientReferenceArrowCount Q S D + 16 * E) (16 * E)) ∧
    (∀ (β : ℝ) (D : Finset (TransverseQuotientSites Q)), βₐ ≤ β →
      quotientDefectActivity β Q S (D : Set _) ≤
        ENNReal.ofReal (2 * Real.exp (2 * Real.exp (-β / 64) *
          (quotientReferenceArrowCount Q S D : ℝ) - β * D.card))) ∧
    (∀ β : ℝ, β₀ ≤ β →
      (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q S)
          ((quotientOneStepFiber_cutoffs Q S).sets J) =
        quotientOmittedMass (quotientFiberBoltzmannWeight β Q S)
          ((quotientOneStepFiber_cutoffs Q S).sets J)) ∧
      Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q S)
        ((quotientOneStepFiber_cutoffs Q S).sets J)) atTop (𝓝 0))
```
* No extra source hypothesis: the theorem has no activity, factorization, or limit premise.
* Absolute constants: `∃ βₐ β₀` precedes every period and reference.
* Fixed SOS reference on physical vertical fibers: `∀ n Θ₁ Θ₂ S`, with
  `Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂`.
* Prescribed column charges and no bubbles: `IsQuotientModification` in
  `InterfaceVerticalGas`, and `QuotientOneStepFiber` in the last clause.
* No nonzero physical vertical period: the first conjunct.
* Exact configuration gas: `InterfaceVerticalGas Q S`, defined above as
  admissible insertion, unique decomposition, and exact excess additivity.
* Enumeration with actual reference arrow counts: the third conjunct.
* Uniform excess-weighted activity estimate: the fourth conjunct.
* Actual normalized fiber limit as J tends to infinity: the final conjunct,
  including the exact omitted-mass expression at every cutoff.
* Full transverse torus and wrapping supports: every support `D` is allowed;
  there is no proper-subset, liftability, or diameter condition.
* No additional coordinate monotonicity: no `AntitoneIn` condition is imposed on gas states.

This theorem states the gas as its configuration insertion/decomposition
identity and additive energy. It does not add a separate displayed equality
between the full configuration partition series and a finite compatible-family sum.

-/
