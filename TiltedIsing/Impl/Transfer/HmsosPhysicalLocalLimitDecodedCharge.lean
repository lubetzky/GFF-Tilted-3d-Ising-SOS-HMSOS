-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDisplacementDecoder
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement

/-! # Charge conservation on the actual decoded planar carrier

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The physical spin is obtained by the inverse of the
sorting-coordinate permutation. Entire columns are compared before
taking any charge. No infinite charge sum is passed through a limit.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Decoded spins in the original physical cube coordinates. -/
def hmsosDecodedPhysicalSpin (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (c : Cube) : Bool :=
  hmsosPlanarDecodedSpin φ σ (c.2.1, c.2.2, c.1)

/-- The same reference in the original physical cube coordinates. -/
def hmsosReferencePhysicalSpin (φ : PlanarFootprintReference) (c : Cube) : Bool :=
  φ.spin (c.2.1, c.2.2, c.1)

/-- The decoded physical spins have exactly the physical height already
read from the finite reference-face list. -/
theorem hmsosDecodedPhysicalSpin_graph
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) (k : ℤ) :
    hmsosDecodedPhysicalSpin φ σ (z.1, z.2, k) =
      decide (k < hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z) :=
  hmsosPlanarDecodedSpin_physicalGraph φ σ z k

/-- The decoder height is the frozen physical column magnetization,
with no change of height convention. -/
theorem hmsosDecodedPhysicalSpin_columnHeight
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) (z : Square) :
    TiltedIsing.columnHeight (hmsosDecodedPhysicalSpin φ σ) z =
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z := rfl

theorem hmsosReferencePhysicalSpin_columnHeight
    (φ : PlanarFootprintReference) (z : Square) :
    TiltedIsing.columnHeight (hmsosReferencePhysicalSpin φ) z =
      hmsosReferencePhysicalHeight φ z := rfl

/-- The actual decoded spin state satisfies both physical HMSOS
constraints, derived from admissible separated marks. -/
theorem hmsosDecodedPhysicalSpin_isHMSOS
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    IsHMSOSSurface (hmsosDecodedPhysicalSpin φ σ) := by
  refine ⟨?_, ?_⟩
  · intro z k
    rw [hmsosDecodedPhysicalSpin_columnHeight]
    exact hmsosDecodedPhysicalSpin_graph φ σ z k
  · intro x y
    rw [hmsosDecodedPhysicalSpin_columnHeight, hmsosDecodedPhysicalSpin_columnHeight]
    exact hmsosPlanarDecodedHeight_antitone_x2 φ σ x y

/-- Pathwise source charge step for the complete decoded family. Every
physical T₁ column has its reference charge and its prescribed ends,
and the physical sorting identity holds on the whole configuration. -/
theorem hmsosPhysicalLocalLimit_decodedChargeConservation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 0 (hmsosDecodedPhysicalSpin φ σ) ∧
      (∀ c : Cube, charge (fiber 0 (hmsosDecodedPhysicalSpin φ σ) c) =
        charge (fiber 0 (hmsosReferencePhysicalSpin φ) c)) ∧
      tetris 0 (hmsosDecodedPhysicalSpin φ σ) = hmsosReferencePhysicalSpin φ := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact hmsosPlanarDecodedSpin_hasFiberEnds φ σ (c.2.1, c.2.2, c.1)
  · intro c
    have h := tetris_preserves_charge 2 (hmsosPlanarDecodedSpin φ σ)
      (hmsosPlanarDecodedSpin_hasFiberEnds φ σ) (c.2.1, c.2.2, c.1)
    rw [hmsosPlanarDecodedSpin_tetris] at h
    exact h.symm
  · funext c
    exact congrFun (hmsosPlanarDecodedSpin_tetris φ σ) (c.2.1, c.2.2, c.1)

/-- At the joint-limit threshold, a separate planar-realizability premise
gives decoded physical graphs satisfying the sorting identity on the
decorated limit. -/
theorem hmsosPhysicalLocalLimit_decodedChargeConservation_of_jointDiagonalLimit
    (h : HmsosJointDiagonalLimitStatement)
    (hvalid : ∀ β θ₁ θ₂ observe Q, 0 < β → 0 < θ₁ → 0 < θ₂ →
      HmsosCommonObservationSystemFaithful observe →
      HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q →
      ∀ᵐ ω ∂(Q : Measure _), HmsosValidPlanarDiagonalData ω)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ observe : ∀ n Θ₁ Θ₂ : ℕ+,
          PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration,
        HmsosCommonObservationSystemFaithful observe ∧
        ∃ Q : ProbabilityMeasure HmsosCommonDiagonalData,
          HmsosStationaryMixingDiagonalLaw Q ∧ HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q ∧
          ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
            ∃ (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ),
              ω.1 = (fun e => decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) ∧
              (∀ A, ω.2 A = hmsosCommonPlanarObservation φ σ A) ∧
              HasFiberEnds 0 (hmsosDecodedPhysicalSpin φ σ) ∧
              tetris 0 (hmsosDecodedPhysicalSpin φ σ) = hmsosReferencePhysicalSpin φ := by
  obtain ⟨β₀, hβ₀, hb⟩ := h θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ
  obtain ⟨observe, ho, Q, hQ, _⟩ := hb β hβ
  refine ⟨observe, ho, Q, hQ.1, hQ.2, ?_⟩
  filter_upwards [hvalid β θ₁ θ₂ observe Q (hβ₀.trans_le hβ) hθ₁ hθ₂ ho hQ.2] with ω hω
  obtain ⟨φ, σ, hφ, hσ⟩ := hω
  have hc := hmsosPhysicalLocalLimit_decodedChargeConservation φ σ
  exact ⟨φ, σ, hφ, hσ, hc.1, hc.2.2⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statements for this provider

These are construction or explicitly named conditional helpers, not a
registration of the parent physical-local-limit or physical-GFF theorem.
The docstring immediately above each declaration gives its tex location.

* Reference/family hypotheses: `φ` is the actual ended monotone reference;
  `σ`, `τ`, and admissible marks have their complete source meanings.
* Windows and coordinates: all displayed `A`, `z`, `c`, `k`, and other
  local data are universally quantified exactly in the Lean statement.
* Quotient hypotheses: equality is of a whole common-list class; no mark
  is quotiented or anchored independently of the rest of its list.
* Law hypotheses: each named `...Statement` or variance input is retained
  verbatim. Thresholds and witnesses occur in the displayed order.
* Convergence and physical-law conditions: where present, `hQ`, `hL`,
  Palm, gradient and displacement conditions are explicit. They are not
  silently discharged by a deterministic decoder identity.
* Conclusions: the final type of each displayed declaration is its exact
  proved conclusion. `..._of_...` declarations remain conditional helpers.

### `hmsosDecodedPhysicalSpin_graph`

```lean
theorem hmsosDecodedPhysicalSpin_graph
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) (k : ℤ) :
    hmsosDecodedPhysicalSpin φ σ (z.1, z.2, k) =
      decide (k < hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z)
```

### `hmsosDecodedPhysicalSpin_columnHeight`

```lean
theorem hmsosDecodedPhysicalSpin_columnHeight
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) (z : Square) :
    TiltedIsing.columnHeight (hmsosDecodedPhysicalSpin φ σ) z =
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z
```

### `hmsosReferencePhysicalSpin_columnHeight`

```lean
theorem hmsosReferencePhysicalSpin_columnHeight
    (φ : PlanarFootprintReference) (z : Square) :
    TiltedIsing.columnHeight (hmsosReferencePhysicalSpin φ) z =
      hmsosReferencePhysicalHeight φ z
```

### `hmsosDecodedPhysicalSpin_isHMSOS`

```lean
theorem hmsosDecodedPhysicalSpin_isHMSOS
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    IsHMSOSSurface (hmsosDecodedPhysicalSpin φ σ)
```

### `hmsosPhysicalLocalLimit_decodedChargeConservation`

```lean
theorem hmsosPhysicalLocalLimit_decodedChargeConservation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 0 (hmsosDecodedPhysicalSpin φ σ) ∧
      (∀ c : Cube, charge (fiber 0 (hmsosDecodedPhysicalSpin φ σ) c) =
        charge (fiber 0 (hmsosReferencePhysicalSpin φ) c)) ∧
      tetris 0 (hmsosDecodedPhysicalSpin φ σ) = hmsosReferencePhysicalSpin φ
```

### `hmsosPhysicalLocalLimit_decodedChargeConservation_of_jointDiagonalLimit`

```lean
theorem hmsosPhysicalLocalLimit_decodedChargeConservation_of_jointDiagonalLimit
    (h : HmsosJointDiagonalLimitStatement)
    (hvalid : ∀ β θ₁ θ₂ observe Q, 0 < β → 0 < θ₁ → 0 < θ₂ →
      HmsosCommonObservationSystemFaithful observe →
      HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q →
      ∀ᵐ ω ∂(Q : Measure _), HmsosValidPlanarDiagonalData ω)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ observe : ∀ n Θ₁ Θ₂ : ℕ+,
          PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration,
        HmsosCommonObservationSystemFaithful observe ∧
        ∃ Q : ProbabilityMeasure HmsosCommonDiagonalData,
          HmsosStationaryMixingDiagonalLaw Q ∧ HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q ∧
          ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
            ∃ (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ),
              ω.1 = (fun e => decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) ∧
              (∀ A, ω.2 A = hmsosCommonPlanarObservation φ σ A) ∧
              HasFiberEnds 0 (hmsosDecodedPhysicalSpin φ σ) ∧
              tetris 0 (hmsosDecodedPhysicalSpin φ σ) = hmsosReferencePhysicalSpin φ
```

-/
