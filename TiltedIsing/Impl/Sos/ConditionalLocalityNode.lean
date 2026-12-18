-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityAnnealedCovariance
public import TiltedIsing.Impl.Sos.EnlargedScalesUniformInstance

/-! # Conditional locality of the complete SOS history
Proposition 6.18 [`prop:sos-conditional-locality`]; the proof of Proposition 6.18 [`prop:sos-conditional-locality`].
The conditional states retain complete histories, with the exact physical
Boltzmann mass proved by `sosCompleteHistoryPMF_apply`. Annealing uses the
volume-selected reference of the same physical matching and its complete
SOS fiber partition. The exact undelivered RG tail is the only additional
condition beyond the requested mixed-envelope statement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.QuotientBudget Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The literal native conclusion proved by `sosConditionalLocality_tv_of_mixedEnvelopes`. -/
def SosConditionalLocalityTVConclusion : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
      ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
          (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ),
        A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r/2) →
        Overlap.TypeGas.localTypeVariation (sosOverlapFullLaw B φ hφ hβ)
          (sosLocalityRestrictedLaw B φ hφ hβ o r) (sosObservedComponentTypes B φ hφ A) ≤
          ENNReal.ofReal (C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
            C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ))

/-- The literal native conclusion proved by `sosConditionalLocality_covariance_of_mixedEnvelopes`. -/
def SosConditionalLocalityCovarianceConclusion : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
      ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ),
        SosTriangleSetsSeparated A A' r →
        ∀ (F H : Finset (SosOverlapComponent B φ hφ) → ℝ),
        Overlap.TypeGas.ObservableOn (G := sosOverlapGasCarrier B φ hφ) (sosObservedComponentTypes B φ hφ A) F →
        Overlap.TypeGas.ObservableOn (G := sosOverlapGasCarrier B φ hφ) (sosObservedComponentTypes B φ hφ A') H →
        ∀ K J : ℝ, 0 ≤ K → 0 ≤ J →
        (∀ X : Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ,
          |F X.1.1| ≤ K) →
        (∀ X : Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ,
          |H X.1.1| ≤ J) →
        let π := sosOverlapFullLaw B φ hφ hβ
        |Overlap.TypeGas.expectation π (fun X => F X*H X) -
          Overlap.TypeGas.expectation π F * Overlap.TypeGas.expectation π H| ≤
          (C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
            C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ))*K*J

/-- The literal native conclusion proved by `sosConditionalLocality_annealedTV_of_mixedEnvelopes`. -/
def SosConditionalLocalityAnnealedTVConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
          (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : NNReal),
        A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r/2) →
        sosImageExpectation β (sosPhysicalImageLocalTV B hβ A o r) ≤
          C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))

/-- The literal native conclusion proved by `sosConditionalLocality_annealedCovariance_of_mixedEnvelopes`. -/
def SosConditionalLocalityAnnealedCovarianceConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : NNReal),
        SosTriangleSetsSeparated A A' r →
        ∀ (F H : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, Finset (SosPhysicalImageComponent B M) → ℝ),
        (∀ M,Overlap.TypeGas.ObservableOn
          (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M))
          (sosObservedComponentTypes B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A) (F M)) →
        (∀ M,Overlap.TypeGas.ObservableOn
          (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M))
          (sosObservedComponentTypes B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A') (H M)) →
        ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        (∀ M,∀ X : Overlap.TypeGas.GasAllowedFamily
          (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)) Set.univ,
          |F M X.1.1| ≤ u) →
        (∀ M,∀ X : Overlap.TypeGas.GasAllowedFamily
          (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)) Set.univ,
          |H M X.1.1| ≤ v) →
        sosImageExpectation β (sosPhysicalImageCovariance B hβ F H) ≤
          C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))*u*v

/-- Source clauses of conditional locality on complete physical history
carriers. Conditional constants precede the inverse temperature; the annealed
constants and thresholds follow the fixed compact slope range. -/
structure SosConditionalLocalityStatement : Prop where
  scalesAvailable : ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
    Nonempty (SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  conditionalTV : SosConditionalLocalityTVConclusion
  conditionalCovariance : SosConditionalLocalityCovarianceConclusion
  annealedTV : SosConditionalLocalityAnnealedTVConclusion
  annealedCovariance : SosConditionalLocalityAnnealedCovarianceConclusion

/-- Conditional assembly of `prop:sos-conditional-locality`. Both
hypotheses are precisely the source dependencies of the proposition;
no switching, enhanced-budget, connection, normalization or averaging
statement is assumed. The tail remains an undelivered RG-output condition. -/
theorem sosConditionalLocality_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hTail : SosInteractingWitnessTailStatement) :
    SosConditionalLocalityStatement := by
  exact ⟨sosEnlargedScales_eventually_uniform,
    sosConditionalLocality_tv_of_mixedEnvelopes hMixed,
    sosConditionalLocality_covariance_of_mixedEnvelopes hMixed,
    sosConditionalLocality_annealedTV_of_mixedEnvelopes hMixed hTail,
    sosConditionalLocality_annealedCovariance_of_mixedEnvelopes hMixed hTail⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## `prop:sos-conditional-locality`

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement) (hTail: SosInteractingWitnessTailStatement):
 SosConditionalLocalityStatement
```

* Exact internal condition: `SosMixedEnvelopesStatement`.
* Exact undelivered RG-output condition: `SosInteractingWitnessTailStatement`, defined in `InteractingWitnessTailStatement.lean`; no theorem proving that output is asserted.
* Large temperature followed by a period threshold: `scalesAvailable` and the eventual clauses of each displayed conclusion.
* Native scales are populated for all sufficiently large periods and all positive twists, not only for one instance.
* Complete full-fiber conditional law: `sosCompleteHistoryPMF_apply` identifies its exact Boltzmann mass under the complete-history decomposition equivalence.
* Source local component list: `localTypeVariation` observes precisely the finite set of complete contributing histories whose enlarged patterns meet `A`; every outer/inner defect and intermediate spin field is retained by a type.
* Kernel: `sosLocalityRestrictedLaw`, with exactly the original activities and only patterns whose whole triangle regions lie in the source ball.
* Observation half-ball and TV: `conditionalTV`, with the original reference-only indicator error.
* Bounded local observables and spatial separation: `conditionalCovariance`; `K,J` are arbitrary uniform bounds and therefore can be chosen as the source sup norms.
* Actual physical image law: `sosImageExpectation`, weighted by `physicalSosMatchingPartition` on the original physical matching carrier.
* The reference in that average is the consistently rooted lift of that same matching: `sosPhysicalImageReference_edges`.
* Averaged TV and absolute conditional covariance: `annealedTV` and `annealedCovariance`, including both exponentials and the same observable factor.
* Conditional constants precede inverse temperature. Annealed constants and their temperature thresholds are selected after fixing K, as required. Separate clause constants may be enlarged and their positive rates decreased on the nonnegative radius carrier to use common constants within each clause.
* The pointwise helpers hold on the whole quotient and the averaged helpers for every nonnegative radius; restriction to the source `r ≤ c_* n` regime is immediate. No contractibility assumption occurs.

The native conclusion definitions, verbatim:

```lean
def SosConditionalLocalityTVConclusion: Prop :=
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
 ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N: ℕ,
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (A: Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
 (o: FlatDiagonalTorus n Θ₁ Θ₂) (r: ℝ),
 A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r/2) →
 Overlap.TypeGas.localTypeVariation (sosOverlapFullLaw B φ hφ hβ)
 (sosLocalityRestrictedLaw B φ hφ hβ o r) (sosObservedComponentTypes B φ hφ A) ≤
 ENNReal.ofReal (C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
 C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ))
```

```lean
def SosConditionalLocalityCovarianceConclusion: Prop :=
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
 ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N: ℕ,
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r: ℝ),
 SosTriangleSetsSeparated A A' r →
 ∀ (F H: Finset (SosOverlapComponent B φ hφ) → ℝ),
 Overlap.TypeGas.ObservableOn (G := sosOverlapGasCarrier B φ hφ) (sosObservedComponentTypes B φ hφ A) F →
 Overlap.TypeGas.ObservableOn (G := sosOverlapGasCarrier B φ hφ) (sosObservedComponentTypes B φ hφ A') H →
 ∀ K J: ℝ, 0 ≤ K → 0 ≤ J →
 (∀ X: Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ,
 |F X.1.1| ≤ K) →
 (∀ X: Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ,
 |H X.1.1| ≤ J) →
 let π := sosOverlapFullLaw B φ hφ hβ
 |Overlap.TypeGas.expectation π (fun X => F X*H X) -
 Overlap.TypeGas.expectation π F * Overlap.TypeGas.expectation π H| ≤
 (C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
 C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ))*K*J
```

```lean
def SosConditionalLocalityAnnealedTVConclusion: Prop :=
 ∀ (K: Set (ℝ × ℝ)), CompactPositiveSlopes K →
 ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
 ∀ β : ℝ, β₀ ≤ β → ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N: ℕ,
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
 ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A: Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
 (o: FlatDiagonalTorus n Θ₁ Θ₂) (r: NNReal),
 A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r/2) →
 sosImageExpectation β (sosPhysicalImageLocalTV B hβ A o r) ≤
 C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))
```

```lean
def SosConditionalLocalityAnnealedCovarianceConclusion: Prop :=
 ∀ (K: Set (ℝ × ℝ)), CompactPositiveSlopes K →
 ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
 ∀ β : ℝ, β₀ ≤ β → ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N: ℕ,
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
 ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r: NNReal),
 SosTriangleSetsSeparated A A' r →
 ∀ (F H: ∀ M: RootingVolumeTorusTiling n Θ₁ Θ₂, Finset (SosPhysicalImageComponent B M) → ℝ),
 (∀ M,Overlap.TypeGas.ObservableOn
 (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M))
 (sosObservedComponentTypes B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A) (F M)) →
 (∀ M,Overlap.TypeGas.ObservableOn
 (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M))
 (sosObservedComponentTypes B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A') (H M)) →
 ∀ u v: ℝ, 0 ≤ u → 0 ≤ v →
 (∀ M,∀ X: Overlap.TypeGas.GasAllowedFamily
 (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)) Set.univ,
 |F M X.1.1| ≤ u) →
 (∀ M,∀ X: Overlap.TypeGas.GasAllowedFamily
 (G := sosOverlapGasCarrier B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)) Set.univ,
 |H M X.1.1| ≤ v) →
 sosImageExpectation β (sosPhysicalImageCovariance B hβ F H) ≤
 C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))*u*v
```
-/
