-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsCompletion
public import TiltedIsing.Impl.Sos.CanonicalFermionsExactSector
public import TiltedIsing.Impl.Sos.CanonicalFermionsBulkIdentity
public import TiltedIsing.Impl.Sos.PlanarHistoryMarkedInput
public import TiltedIsing.Impl.Sos.CanonicalFermionsExceptionSize
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalTransfer
public import TiltedIsing.Impl.Sos.CanonicalFermionsGrassmannBounds

/-! # Source clauses for verification of the two-step SOS RG input
§4 [`sec:model-grassmann`]. Each proposition below is the literal
native-carrier conclusion of the cited provider. In particular no one-step
coefficient is substituted for a two-step history sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
local instance rgClausesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Native source conclusion supplied by `sosCanonicalFermions_completionIdentity_of_mixedEnvelopes`. -/
def SosRgCompletionConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
        (∀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
          sosCanonicalCompletion K hK B M ≠ ⊤ ∧ 0 < sosCanonicalCompletion K hK B M) ∧
        (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
          sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
            ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess)))

/-- Native source conclusion supplied by `sosCanonicalFermions_exactSector_of_mixedEnvelopes`. -/
def SosRgSectorConclusion (hInput : HoneycombTorusParitySignInput) : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
        (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
          sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
            ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) ∧
        (∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
          let w := fun r => (ω r : ℂ)
          let k := exactSectorTargetExponent n Θ₁ Θ₂
          (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ≠ 0 ∧
          ∀ A : PeriodicTile n Θ₁ Θ₂ → ℂ,
            sosCanonicalNu K hK B A =
              (sosCanonicalSectorPolynomial K hK B (fun M => exactSectorMatchingSource M A) w).coeff k /
                (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ∧
            ∀ y : Fin 3 → ℂ, y 0 = 1 →
              sosCanonicalBerezin K hK B ω y A =
                MvPolynomial.eval (fun i : Fin 2 => y i.succ)
                  (sosCanonicalSectorPolynomial K hK B
                    (fun M => exactSectorMatchingSource M A) w))

/-- Native source conclusion supplied by `sosCanonicalFermions_bulkWindowIdentity_of_mixedEnvelopes`. -/
def SosRgBulkWindowConclusion : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (w : LiquidHoneycombWeights) (μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
        (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
        (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
        (hadj : ∀ e ∈ G.edges,
          honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
        (Ω : Finset (HexVertex × HexVertex)) (a : WindowEdge G → ℂ),
        (∀ R : Finset (WindowEdge G), sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤) ∧
        (∫ M, sosBulkWindowSourceObservable G b u β Ω a (planeWindowRecord G b u M) ∂μ) =
          gaussianExpectation (planePatternFreeKernel w b u) (planePatternFreeKernel_det_ne_zero w b u)
            (bipartiteSourceInteractionExponential (sosBulkWindowCoefficient G b u β Ω)
              (fun e => completedWindowKernel (physicalWindowKernel w b u)
                (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a))

/-- Native source conclusion supplied by `sosMarkedInput_node`. -/
def SosRgMarkedConclusion : Prop :=
  ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun β : ℝ => historyRadius β / 2) atTop atTop ∧
        ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
        ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
        (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
          (((sosCanonicalCoefficients K hK B P).2.1).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
          (((sosCanonicalCoefficients K hK B P).2.2).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
        (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
          sosCanonicalMarkedInsertion β root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
          arbitraryMarkedThinCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) +
          arbitraryMarkedFatCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)) ∧
        ArbitraryMarkedPartialEnvelopeConclusion sosMarkedWitnessConstant β c (ε β)
          sosCanonicalMarkedReferences root s
          (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
          (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)

/-- Native source conclusion supplied by `sosCanonicalFermions_exceptionSize`. -/
def SosRgExceptionsConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        ¬ IsSmallSosCanonicalPattern K hK P → c * (n : ℝ) ≤ P.card

/-- Native source conclusion supplied by `sosCanonicalCoefficients_small_eq`. -/
def SosRgSmallAgreementConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hn : 1000 ≤ (n : ℕ))
      (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hs : IsSmallSosCanonicalPattern K hK P) (E : SosCanonicalPlanarExtension P),
      sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β E.pattern

/-- All canonical coefficient and source clauses used by the SOS RG
verification, including the absolute marked collection bounds. The exact
sector identity is conditional on the honeycomb-parity input. -/
structure SosRgVerifiedClauses (hInput : HoneycombTorusParitySignInput) : Prop where
  completion : SosRgCompletionConclusion
  sector : SosRgSectorConclusion hInput
  bulkWindow : SosRgBulkWindowConclusion
  marked : SosRgMarkedConclusion
  exceptions : SosRgExceptionsConclusion
  smallAgreement : SosRgSmallAgreementConclusion
  coefficientSources : SosCanonicalGrassmannBounds

/-- The native SOS coefficient and source verification for
`thm:history-rg-input#verify-input`. Mixed envelopes are the exact internal
condition; the honeycomb-parity and weighted-bulk inputs are used only in sector projection and the
bulk free expectation respectively. -/
theorem sosRgInput_verifiedClauses_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgVerifiedClauses hInput := by
  exact {
    completion := sosCanonicalFermions_completionIdentity_of_mixedEnvelopes hMixed,
    sector := sosCanonicalFermions_exactSector_of_mixedEnvelopes hMixed hInput,
    bulkWindow := sosCanonicalFermions_bulkWindowIdentity_of_mixedEnvelopes hMixed hbulk,
    marked := sosMarkedInput_node,
    exceptions := sosCanonicalFermions_exceptionSize,
    smallAgreement := sosCanonicalCoefficients_small_eq,
    coefficientSources := sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes hMixed }

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

The native source conclusion definitions are verbatim below. Their types
retain all original scopes, including eventual β, n₀ after β, all twists,
all sources, and every internal decoration summed before a bound.

### `SosRgCompletionConclusion`

```lean
def SosRgCompletionConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
        (∀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
          sosCanonicalCompletion K hK B M ≠ ⊤ ∧ 0 < sosCanonicalCompletion K hK B M) ∧
        (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
          sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
            ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess)))
```

### `SosRgSectorConclusion`

```lean
def SosRgSectorConclusion (hInput : HoneycombTorusParitySignInput) : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
        (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
          sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
            ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) ∧
        (∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
          let w := fun r => (ω r : ℂ)
          let k := exactSectorTargetExponent n Θ₁ Θ₂
          (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ≠ 0 ∧
          ∀ A : PeriodicTile n Θ₁ Θ₂ → ℂ,
            sosCanonicalNu K hK B A =
              (sosCanonicalSectorPolynomial K hK B (fun M => exactSectorMatchingSource M A) w).coeff k /
                (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ∧
            ∀ y : Fin 3 → ℂ, y 0 = 1 →
              sosCanonicalBerezin K hK B ω y A =
                MvPolynomial.eval (fun i : Fin 2 => y i.succ)
                  (sosCanonicalSectorPolynomial K hK B
                    (fun M => exactSectorMatchingSource M A) w))
```

### `SosRgBulkWindowConclusion`

```lean
def SosRgBulkWindowConclusion : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (w : LiquidHoneycombWeights) (μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
        (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
        (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
        (hadj : ∀ e ∈ G.edges,
          honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
        (Ω : Finset (HexVertex × HexVertex)) (a : WindowEdge G → ℂ),
        (∀ R : Finset (WindowEdge G), sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤) ∧
        (∫ M, sosBulkWindowSourceObservable G b u β Ω a (planeWindowRecord G b u M) ∂μ) =
          gaussianExpectation (planePatternFreeKernel w b u) (planePatternFreeKernel_det_ne_zero w b u)
            (bipartiteSourceInteractionExponential (sosBulkWindowCoefficient G b u β Ω)
              (fun e => completedWindowKernel (physicalWindowKernel w b u)
                (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a))
```

### `SosRgMarkedConclusion`

```lean
def SosRgMarkedConclusion : Prop :=
  ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun β : ℝ => historyRadius β / 2) atTop atTop ∧
        ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
        ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
        (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
          (((sosCanonicalCoefficients K hK B P).2.1).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
          (((sosCanonicalCoefficients K hK B P).2.2).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
        (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
          sosCanonicalMarkedInsertion β root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
          arbitraryMarkedThinCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) +
          arbitraryMarkedFatCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
            (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
            (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)) ∧
        ArbitraryMarkedPartialEnvelopeConclusion sosMarkedWitnessConstant β c (ε β)
          sosCanonicalMarkedReferences root s
          (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
          (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)
```

### `SosRgExceptionsConclusion`

```lean
def SosRgExceptionsConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        ¬ IsSmallSosCanonicalPattern K hK P → c * (n : ℝ) ≤ P.card
```

### `SosRgSmallAgreementConclusion`

```lean
def SosRgSmallAgreementConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hn : 1000 ≤ (n : ℕ))
      (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hs : IsSmallSosCanonicalPattern K hK P) (E : SosCanonicalPlanarExtension P),
      sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β E.pattern
```

### `sosRgInput_verifiedClauses_of_mixedEnvelopes`

```lean
theorem sosRgInput_verifiedClauses_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgVerifiedClauses hInput
```

* Conditional helper: the exact mixed-envelope Prop is `hMixed`.
* Honeycomb-parity input: `hInput`, consumed by `sector` only.
* Weighted-bulk input: `hbulk`, consumed by `bulkWindow` only. The conclusion quantifies
  any free liquid law with the local-limit properties, so the free-liquid input is unnecessary.
* Positive completion and the actual fiber sum: `completion`.
* Exact fixed-sector projection and Berezin identity: `sector`.
* Common planar window history partition and free expectation: `bulkWindow`.
* Six-class marked bound with all overlapping collections summed: `marked`.
* Linear size of nonsmall exceptions: `exceptions`.
* Small torus coefficients equal every planar extension: `smallAgreement`.
* Thin/fat coefficients, rooted counts, geometry, analyticity and all source
  bounds: `coefficientSources`, with the complete field-by-field statement in
  `CanonicalFermionsGrassmannBounds.lean`.
* This record is the native coefficient/source part of the verification;
  the physical law and quotient identification are assembled separately.
-/
