-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCouplingConvergence

/-! # The decoded displacement has the actual physical limiting law

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The identification uses the exact
common-root finite Gibbs law and continuous finite-window decoding.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The displacement at the rooted physical origin. -/
def hmsosPhysicalPairDisplacement (p : (HexCoord → ℤ) × (HexCoord → ℤ)) : ℤ := p.2 0-p.1 0

theorem hmsosPhysicalPairDisplacement_continuous : Continuous hmsosPhysicalPairDisplacement := by
  unfold hmsosPhysicalPairDisplacement
  fun_prop

/-- The physical-origin displacement law of one physical coupling. -/
def hmsosPhysicalCouplingDisplacementLaw
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))) : ProbabilityMeasure ℤ :=
  μ.map hmsosPhysicalPairDisplacement

/-- Origin displacement can be evaluated after observing the singleton window. -/
theorem hmsosPhysicalCouplingDisplacementLaw_window
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))) :
    (μ.map (hmsosPhysicalPairWindow {0})).map hmsosOriginWindowDisplacement =
      hmsosPhysicalCouplingDisplacementLaw μ := by
  apply Subtype.ext
  change ((μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map
    (hmsosPhysicalPairWindow {0})).map hmsosOriginWindowDisplacement =
      (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map hmsosPhysicalPairDisplacement
  rw [Measure.map_map hmsosOriginWindowDisplacement_continuous.measurable
    (hmsosPhysicalPairWindow_continuous {0}).measurable]
  rfl

/-- Actual physical displacement measures have the decoded displacement
as a subsequential limit, using the identity subsequence. -/
theorem hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hlocal : Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
      (hmsosPhysicalPairWindow {0})) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow {0})))) :
    HmsosDisplacementSubsequentialLimit
      (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k))
      (hmsosPhysicalCouplingDisplacementLaw μ) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlocal
    hmsosOriginWindowDisplacement_continuous
  simp only [hmsosPhysicalCouplingDisplacementLaw_window] at ht
  refine ⟨id,strictMono_id,?_⟩
  intro r
  have hc := physicalPalm_tendsto_measure_clopen ht ({r} : Set ℤ) (isClopen_discrete _)
  have he := (ENNReal.continuous_coe.tendsto _).comp hc
  have hm (k : ℕ) : ((hmsosPhysicalCouplingDisplacementLaw
      (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k))) : Measure ℤ) =
      hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k) :=
    hmsosPhysicalCommonRootMeasure_displacement β (n k) (Θ₁ k) (Θ₂ k)
  simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hm,id_eq] using he

/-- The exact limiting-moments output now applies to the actual decoded
physical coupling, with no displacement-law identification premise. -/
theorem hmsosPhysicalCouplingDisplacementLaw_bounds_of_limitingMoments
    (h : HmsosJointExponentialLimitingMomentsStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ C c c' : ℝ, ∃ Cp : ℝ → ℝ,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧ (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ (β : ℝ) (hβ : 0 < β), β₀ ≤ β →
        ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
          Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
            (hmsosPhysicalPairWindow {0})) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow {0}))) →
          HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp := by
  obtain ⟨β₀,C,c,c',Cp,hβ₀,hC,hc,hc',hCp,hb⟩ := h θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀,C,c,c',Cp,hβ₀,hC,hc,hc',hCp,?_⟩
  intro β hβ hβ₀ n Θ₁ Θ₂ hw μ hlocal
  exact (hb β hβ₀ n Θ₁ Θ₂ hw).2 _
    (hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit β hβ n Θ₁ Θ₂ μ hlocal)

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

### `hmsosPhysicalPairDisplacement_continuous`

```lean
theorem hmsosPhysicalPairDisplacement_continuous: Continuous hmsosPhysicalPairDisplacement
```

### `hmsosPhysicalCouplingDisplacementLaw_window`

```lean
theorem hmsosPhysicalCouplingDisplacementLaw_window
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))):
 (μ.map (hmsosPhysicalPairWindow {0})).map hmsosOriginWindowDisplacement =
 hmsosPhysicalCouplingDisplacementLaw μ
```

### `hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit`

```lean
theorem hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit
 (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
 (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
 (hlocal: Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 (hmsosPhysicalPairWindow {0})) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow {0})))):
 HmsosDisplacementSubsequentialLimit
 (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k))
 (hmsosPhysicalCouplingDisplacementLaw μ)
```

### `hmsosPhysicalCouplingDisplacementLaw_bounds_of_limitingMoments`

```lean
theorem hmsosPhysicalCouplingDisplacementLaw_bounds_of_limitingMoments
 (h: HmsosJointExponentialLimitingMomentsStatement)
 (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ β₀ C c c' : ℝ, ∃ Cp: ℝ → ℝ,
 0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧ (∀ p: ℝ, 0 < p → 0 < Cp p) ∧
 ∀ (β : ℝ) (hβ : 0 < β), β₀ ≤ β →
 ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
 ∀ μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
 Tendsto (fun k => (hmsosPhysicalCommonRootLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
 (hmsosPhysicalPairWindow {0})) atTop (𝓝 (μ.map (hmsosPhysicalPairWindow {0}))) →
 HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp
```

-/
