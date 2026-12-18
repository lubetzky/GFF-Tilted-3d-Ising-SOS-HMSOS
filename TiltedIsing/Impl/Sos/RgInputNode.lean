-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.RgInputVerifiedClauses
public import TiltedIsing.Impl.Sos.EnlargedScalesUniformInstance
public import TiltedIsing.Impl.Sos.FiberPressureComplete
public import TiltedIsing.Impl.Transfer.PhysicalSosLawNode
public import TiltedIsing.Impl.Sos.SosHistoryFiber
public import TiltedIsing.Impl.Sos.PlanarHistorySmallLocalityNode
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTests

/-! # The SOS RG input in its physical coefficient carriers
Theorem 4.7 [`thm:history-rg-input`], §4 [`sec:model-grassmann`]. The field
statements retain the actual physical law, complete history partition,
canonical extension, common planar histories, coefficient/source bounds,
and marked overlapping-collection bounds. The only internal conditional
input is the exact mixed-envelope statement. The honeycomb-parity input enters
the fixed-sector identity; the weighted-bulk input enters the infinite free expectation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Transfer Filter Topology MeasureTheory
open scoped Classical
noncomputable section
local instance rgInputNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The full source conclusion supplied by `sosFiberPressure_node`. -/
def SosRgFiberPressureConclusion : Prop :=
  (∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
          (hφ : IsMonotoneSurface φ.1),
          1 ≤ (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
          (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
              (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))) ∧
      (∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
          (hφ : IsMonotoneSurface φ.1),
        let w := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
        (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
          (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
            (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
        (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
          1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
        Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0)) ∧
      (∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
        t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
          (hφ : IsMonotoneSurface φ.1),
        (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
          sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ)

/-- The full source conclusion supplied by `physicalSosLaw_node`. -/
def SosRgPhysicalLawConclusion : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+),
      Summable (physicalSosAtomWeight β n Θ₁ Θ₂) ∧
      IsProbabilityMeasure (physicalSosLaw β n Θ₁ Θ₂) ∧
      physicalSosAtomPartition β n Θ₁ Θ₂ =
        (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
          ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M ∧
      (∀ f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ, (∃ B : ℝ, ∀ S, ‖f S‖ ≤ B) →
        Summable (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => physicalSosHeightWeight β p.2.1 *
            physicalSosRootAverage f (physicalSosRootOfHeight p.2.1)) ∧
        physicalSosDiagonalRootExpectation β f = physicalSosExpectation β f) ∧
      (∀ (z : ℤ × ℤ) (f : (Fin 3 → Fin 2 → (ℤ × ℤ) → ℤ) → ℝ),
        (∃ B : ℝ, ∀ g, ‖f g‖ ≤ B) →
        Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ => physicalSosAtomWeight β n Θ₁ Θ₂ S *
          f (physicalSosJointGradient S.1)) ∧
        (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
          f (fun j i x => physicalSosJointGradient S.1 j i (x+z))) /
          physicalSosAtomPartition β n Θ₁ Θ₂ =
        (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
          f (physicalSosJointGradient S.1)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
      (physicalSosPalmProbability β n Θ₁ Θ₂ =
        (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) ∧
        0 < physicalSosPalmProbability β n Θ₁ Θ₂) ∧
      (∀ f : PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ,
        physicalSosPalmRestrictedExpectation β f / physicalSosPalmProbability β n Θ₁ Θ₂ =
          (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
            f (physicalSosPalmCommonRoot S)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
      (∀ C : PhysicalSosHeightCutoffs n Θ₁ Θ₂,
        Monotone (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
        Tendsto (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
          (𝓝 (physicalSosAtomPartition β n Θ₁ Θ₂)) ∧
        (∀ k, physicalSosTV β n Θ₁ Θ₂ (C.sets k) = physicalSosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
        Tendsto (fun k => physicalSosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0))

/-- The full source conclusion supplied by `sosHistoryFiber_identity`. -/
def SosRgHistoryFiberConclusion : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M),
      (∀ β : ℝ,
        sosHistoryPartitionFunction n Θ₁ Θ₂ M φ.1 β =
          sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β) ∧
      (∀ β : ℝ,
        Tendsto (fun J => sosHistoryIteratedTruncatedPartitionFunction
          n Θ₁ Θ₂ M J φ.1 β) atTop
            (nhds (sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β)))

/-- The full source conclusion supplied by `sosSmallLocality_node`. -/
def SosRgLiteralLocalityConclusion : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      (∀ {φ : Cube → Bool} (P : PlanarSurfacePattern φ)
        (A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
        (hA : PlanarOuterFamilySeparated A),
        (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) →
        let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
        (∀ c, H c ≠ φ c → InEnlargedPlanarPatternBox P 2 c) ∧
        (∀ c i, IsSurfacePlaquette H c i → ¬ IsSurfacePlaquette φ c i → InEnlargedPlanarPatternBox P 3 c) ∧
        PlanarOuterPatternDiameterBound P H) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
        n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
          ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
          HasFlatDiameter n Θ₁ Θ₂
            (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
          ∃ Q : SosPlanarHistoryPattern,
            Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
            Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles : Set _) ∧
            (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
              sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
              sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) = sosPlanarEnlargedParts β Q

/-- The full source conclusion supplied by `sosPlanarEnlargedParts_translation`. -/
def SosRgPlanarTranslationConclusion : Prop :=
  ∀ (v : Cube) (φ : PlanarFootprintReference)
      (β : ℝ) (Q : Finset (HexVertex × HexVertex)),
      sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
        sosPlanarEnlargedCoefficientAt φ β Q ∧
      sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
        sosPlanarEnlargedThinCoefficientAt φ β Q ∧
      sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
        sosPlanarEnlargedFatCoefficientAt φ β Q

/-- The native physical and coefficient conclusion of Theorem 4.7 [`thm:history-rg-input`].
All constants keep the scopes in the displayed definitions, before the
volumes, twists, references and patterns to which each bound applies. -/
structure SosRgInputConclusion (hInput : HoneycombTorusParitySignInput) : Prop where
  coefficientSourceMarked : SosRgVerifiedClauses hInput
  mixed : SosMixedEnvelopesStatement
  fiberPressure : SosRgFiberPressureConclusion
  physicalLaw : SosRgPhysicalLawConclusion
  historyFiber : SosRgHistoryFiberConclusion
  literalLocality : SosRgLiteralLocalityConclusion
  planarTranslation : SosRgPlanarTranslationConclusion
  scalesAvailable : ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
    Nonempty (SosEnlargedCoefficientScales n Θ₁ Θ₂ β)

/-- `thm:history-rg-input#verify-input` on the native SOS pattern carriers.
The provider record contains the positive, envelope, locality, source,
exact-sector and marked checks with their literal quantitative statements. -/
theorem sosRgInput_verifyInput_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgVerifiedClauses hInput :=
  sosRgInput_verifiedClauses_of_mixedEnvelopes hMixed hInput hbulk

/-- Conditional assembly for Theorem 4.7 [`thm:history-rg-input`]. No physical rooting,
height-cutoff removal, history sum or locality bridge is assumed. -/
theorem sosRgInput_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgInputConclusion hInput := by
  exact ⟨sosRgInput_verifyInput_of_mixedEnvelopes hMixed hInput hbulk,hMixed,
    sosFiberPressure_node,physicalSosLaw_node,sosHistoryFiber_identity,
    sosSmallLocality_node,sosPlanarEnlargedParts_translation,sosEnlargedScales_eventually_uniform⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

### `SosRgFiberPressureConclusion`

```lean
def SosRgFiberPressureConclusion: Prop :=
 (∃ C t₀ : ℝ, 0 < C ∧ ∀ t: ℝ, t₀ ≤ t →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1),
 1 ≤ (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
 (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))) ∧
 (∃ t₀ : ℝ, ∀ t: ℝ, t₀ ≤ t →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1),
 let w := fun h: twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
 (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
 (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
 (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
 (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
 1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
 Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0)) ∧
 (∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
 t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1),
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
 (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
 sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ)
```

### `SosRgPhysicalLawConclusion`

```lean
def SosRgPhysicalLawConclusion: Prop :=
 ∀ (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+),
 Summable (physicalSosAtomWeight β n Θ₁ Θ₂) ∧
 IsProbabilityMeasure (physicalSosLaw β n Θ₁ Θ₂) ∧
 physicalSosAtomPartition β n Θ₁ Θ₂ =
 (((n: ℕ): ℝ)^2 / ((n: ℕ) * ((n: ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)): ℕ)) *
 ∑' M: RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M ∧
 (∀ f: PhysicalSosRoot n Θ₁ Θ₂ → ℝ, (∃ B: ℝ, ∀ S, ‖f S‖ ≤ B) →
 Summable (fun p: (Σ M: RootingVolumeTorusTiling n Θ₁ Θ₂,
 PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => physicalSosHeightWeight β p.2.1 *
 physicalSosRootAverage f (physicalSosRootOfHeight p.2.1)) ∧
 physicalSosDiagonalRootExpectation β f = physicalSosExpectation β f) ∧
 (∀ (z: ℤ × ℤ) (f: (Fin 3 → Fin 2 → (ℤ × ℤ) → ℤ) → ℝ),
 (∃ B: ℝ, ∀ g, ‖f g‖ ≤ B) →
 Summable (fun S: PhysicalSosRoot n Θ₁ Θ₂ => physicalSosAtomWeight β n Θ₁ Θ₂ S *
 f (physicalSosJointGradient S.1)) ∧
 (∑' S: PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
 f (fun j i x => physicalSosJointGradient S.1 j i (x+z))) /
 physicalSosAtomPartition β n Θ₁ Θ₂ =
 (∑' S: PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
 f (physicalSosJointGradient S.1)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
 (physicalSosPalmProbability β n Θ₁ Θ₂ =
 (((n: ℕ): ℝ)^2 / ((n: ℕ) * ((n: ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)): ℕ)) ∧
 0 < physicalSosPalmProbability β n Θ₁ Θ₂) ∧
 (∀ f: PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ,
 physicalSosPalmRestrictedExpectation β f / physicalSosPalmProbability β n Θ₁ Θ₂ =
 (∑' S: PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
 f (physicalSosPalmCommonRoot S)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
 (∀ C: PhysicalSosHeightCutoffs n Θ₁ Θ₂,
 Monotone (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
 Tendsto (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
 (𝓝 (physicalSosAtomPartition β n Θ₁ Θ₂)) ∧
 (∀ k, physicalSosTV β n Θ₁ Θ₂ (C.sets k) = physicalSosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
 Tendsto (fun k => physicalSosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0))
```

### `SosRgHistoryFiberConclusion`

```lean
def SosRgHistoryFiberConclusion: Prop :=
 ∀ (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M),
 (∀ β : ℝ,
 sosHistoryPartitionFunction n Θ₁ Θ₂ M φ.1 β =
 sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β) ∧
 (∀ β : ℝ,
 Tendsto (fun J => sosHistoryIteratedTruncatedPartitionFunction
 n Θ₁ Θ₂ M J φ.1 β) atTop
 (nhds (sosHistoryIteratedPartitionFunction n Θ₁ Θ₂ M φ.1 β)))
```

### `SosRgLiteralLocalityConclusion`

```lean
def SosRgLiteralLocalityConclusion: Prop :=
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 (∀ {φ : Cube → Bool} (P: PlanarSurfacePattern φ)
 (A: Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)))
 (hA: PlanarOuterFamilySeparated A),
 (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support: Set Square)) ⊆ P.faces) →
 let H := planarOuterIntermediate (TiltedIsing.columnHeight φ) A
 (∀ c, H c ≠ φ c → InEnlargedPlanarPatternBox P 2 c) ∧
 (∀ c i, IsSurfacePlaquette H c i → ¬ IsSurfacePlaquette φ c i → InEnlargedPlanarPatternBox P 3 c) ∧
 PlanarOuterPatternDiameterBound P H) ∧
 ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: SosPlanarHistoryPattern,
 Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles: Set _) ∧
 (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
 sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
 sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) = sosPlanarEnlargedParts β Q
```

### `SosRgPlanarTranslationConclusion`

```lean
def SosRgPlanarTranslationConclusion: Prop :=
 ∀ (v: Cube) (φ : PlanarFootprintReference)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)),
 sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedCoefficientAt φ β Q ∧
 sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedThinCoefficientAt φ β Q ∧
 sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedFatCoefficientAt φ β Q
```

### `thm:history-rg-input#verify-input`

```lean
theorem sosRgInput_verifyInput_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement) (hInput: HoneycombTorusParitySignInput)
 (hbulk: WeightedBulkLocalStatisticsInput): SosRgVerifiedClauses hInput
```

* This is a conditional helper, under the exact internal `SosMixedEnvelopesStatement`.
* The honeycomb-parity input is exactly `HoneycombTorusParitySignInput`; only sector projection uses it.
* The weighted-bulk input is exactly `WeightedBulkLocalStatisticsInput`; only the infinite
 free expectation uses it. Every permitted free liquid law is quantified.
* The free-liquid input is unnecessary because the bulk clause does not assert law existence.
* Positive and finite completed weight: `completion` in the conclusion record.
* Thin/fat coefficient envelopes and entropy, including the periodic correction:
 `coefficientSources.planarLabelled`, `.planarGeometry`, `.planarEntropy`, `.torusEntropy`.
* Common bulk and linearly large exceptions: `smallAgreement` and `exceptions`.
* Source identities and uniform source bounds: `coefficientSources.torusSources`,
 `.torusAlgebra`, `.planarAlgebra`, `.torusEntire`, `.entire`.
* The exact fixed-count projection and signed Grassmann expansion: `sector`.
* The actual bulk-window history identity: `bulkWindow`.
* The absolute marked coefficient and rooted-count requirements: `marked`.
* Every coefficient in these clauses is an already summed SOS history coefficient.

### Theorem 4.7 [`thm:history-rg-input`]

```lean
theorem sosRgInput_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement) (hInput: HoneycombTorusParitySignInput)
 (hbulk: WeightedBulkLocalStatisticsInput): SosRgInputConclusion hInput
```

* Conditional scope and R1 conditions: exactly those of the verification helper above.
* Sufficiently large β and n after β in a compact positive slope range:
 the eventual β / `∃ n₀` clauses inside `coefficientSourceMarked`.
* Canonical extension, Grassmann expansion, four quantitative coefficient/source
 requirements, periodic correction, small-pattern agreement, exact-sector
 projection, absolute signed bounds and marked input: `coefficientSourceMarked`.
* Exact positive gas of complete histories and its thin/fat split: `mixed`.
* Finite actual fiber sums after cutoff removal and uniform pressure: `fiberPressure`.
* Consistent rooting, actual physical quotient law, physical matching-partition
 ratio, uniform-root sampling, Palm conditioning and exhausting cutoff limit:
 `physicalLaw`, the full `physicalSosLaw_node` conclusion.
* Exact inverse-step fiber identity with its finite-volume truncation limit:
 `historyFiber`, in the carrier.
* History confinement and literal common planar coefficients: `literalLocality`.
* A common translation-covariant planar history family: `planarTranslation`.
* Actual scale records exist on every sufficiently large period after temperature: `scalesAvailable`, proved by `sosEnlargedScales_eventually_uniform`.
* Native source clauses are retained explicitly. This module does not assert
 an identification with a separately constructed generic `RGAdmissible` record.
-/
