-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Measurable full-column support of the reconstructed physical law

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Sorting is checked on entire columns after decoding,
with no passage of an infinite charge sum through a weak limit.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The total source charge is measurable on the whole countable-fiber carrier. -/
theorem hmsosCharge_measurable : Measurable charge := by
  have hp : Measurable (fun ω : ℤ → Bool => {z : ℤ | 0 ≤ z ∧ ω z = true}) := by
    apply measurable_pi_lambda
    intro z
    fun_prop
  have hn : Measurable (fun ω : ℤ → Bool => {z : ℤ | z < 0 ∧ ω z = false}) := by
    apply measurable_pi_lambda
    intro z
    fun_prop
  have hc : Measurable (fun n : ℕ => (n : ℤ)) := measurable_of_countable _
  exact (hc.comp (measurable_ncard.comp hp)).sub (hc.comp (measurable_ncard.comp hn))

/-- Sorting is a Borel map on complete spin configurations. -/
theorem hmsosTetris_measurable (i : Fin 3) : Measurable (tetris i) := by
  apply measurable_pi_lambda
  intro c
  have hf : Measurable (fun σ : Cube → Bool => fiber i σ c) := by
    apply measurable_pi_lambda
    intro z
    exact measurable_pi_apply _
  have hc := hmsosCharge_measurable.comp hf
  change Measurable (fun σ : Cube → Bool => decide (cubeCoord c i < charge (fiber i σ c)))
  exact (measurable_of_countable (fun k : ℤ => decide (cubeCoord c i < k))).comp hc

/-- Occupied graphs are Borel functions of the entire physical height field. -/
theorem hmsosOccupiedCube_measurable : Measurable occupiedCubeConfiguration := by
  apply measurable_pi_lambda
  intro c
  exact (measurable_of_countable (fun k : ℤ => decide (c.2.2 < k))).comp
    (measurable_pi_apply (c.1,c.2.1))

/-- The actual full-configuration sorting event is measurable. -/
theorem hmsosPhysicalSortingEvent_measurable : MeasurableSet
    {p : (HexCoord → ℤ) × (HexCoord → ℤ) |
      tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1} :=
  measurableSet_eq_fun ((hmsosTetris_measurable 0).comp
    (hmsosOccupiedCube_measurable.comp measurable_snd))
      (hmsosOccupiedCube_measurable.comp measurable_fst)

/-- The reconstructed physical law has its retained height constraint
and the source Tetris identity on one whole-configuration event. -/
theorem hmsosDecodedPhysicalCoupling_support
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure _),HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ p ∂(hmsosDecodedPhysicalCoupling Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
      (∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
        tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1 := by
  have hmono : MeasurableSet {p : (HexCoord → ℤ) × (HexCoord → ℤ) |
      ∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)} := by measurability
  apply (ae_map_iff hmsosDecodedCommonPair_measurable.aemeasurable
    (hmono.inter hmsosPhysicalSortingEvent_measurable)).mpr
  filter_upwards [hmsosDecodedCommonPair_realized_ae M₀ Q hvalid L hmarg hpos] with ω hω
  obtain ⟨M,he,σ,hM,hD,hpair,hwin,hsort⟩ := hω
  rw [hpair]
  constructor
  · exact hmsosPlanarDecodedHeight_antitone_x2 (hmsosPalmPlanarReference M he) σ
  · have hH : occupiedCubeConfiguration
        (hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ)) =
        hmsosDecodedPhysicalSpin (hmsosPalmPlanarReference M he) σ := by
      funext c
      exact (hmsosDecodedPhysicalSpin_graph _ σ (c.1,c.2.1) c.2.2).symm
    have hφ : occupiedCubeConfiguration (physicalPalmReferenceHeight M) =
        hmsosReferencePhysicalSpin (hmsosPalmPlanarReference M he) := by
      funext c
      have hh := hmsosReferencePhysicalHeight_graph (hmsosPalmPlanarReference M he) (c.1,c.2.1) c.2.2
      rw [hmsosPalmPlanarReference_physicalHeight] at hh
      exact hh.symm
    change tetris 0 (occupiedCubeConfiguration
      (hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ))) =
        occupiedCubeConfiguration (physicalPalmReferenceHeight M)
    rw [hH,hφ]
    exact hsort

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosCharge_measurable`

```lean
theorem hmsosCharge_measurable: Measurable charge
```

### `hmsosTetris_measurable`

```lean
theorem hmsosTetris_measurable (i: Fin 3): Measurable (tetris i)
```

### `hmsosOccupiedCube_measurable`

```lean
theorem hmsosOccupiedCube_measurable: Measurable occupiedCubeConfiguration
```

### `hmsosPhysicalSortingEvent_measurable`

```lean
theorem hmsosPhysicalSortingEvent_measurable: MeasurableSet
 {p: (HexCoord → ℤ) × (HexCoord → ℤ) |
 tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1} :=
 measurableSet_eq_fun ((hmsosTetris_measurable 0).comp
 (hmsosOccupiedCube_measurable.comp measurable_snd))
 (hmsosOccupiedCube_measurable.comp measurable_fst)

/-- The reconstructed physical law has its retained height constraint
and the source Tetris identity on one whole-configuration event. -/
theorem hmsosDecodedPhysicalCoupling_support
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _),HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)):
 ∀ᵐ p ∂(hmsosDecodedPhysicalCoupling Q: Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
 (∀ x y: ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
 tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1
```

### `hmsosDecodedPhysicalCoupling_support`

```lean
theorem hmsosDecodedPhysicalCoupling_support
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _),HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)):
 ∀ᵐ p ∂(hmsosDecodedPhysicalCoupling Q: Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
 (∀ x y: ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
 tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1
```

-/
