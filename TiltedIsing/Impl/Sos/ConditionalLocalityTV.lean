-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityConnectingEstimate

/-! # Conditional TV locality on complete SOS component histories
Proposition 6.18 [`prop:sos-conditional-locality`]. The state of a component is its
entire contributing two-step history; the exact decomposition equivalence
recovers these histories from the complete physical fiber.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface.QuotientBudget MeasureTheory Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The source restricted gas: every triangle of every enlarged pattern
lies in the radius-r ball, with the original complete-history activity. -/
def sosLocalityRestrictedLaw {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (hβ : sosKernelTemperatureThreshold ≤ β) (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ) :=
  sosOverlapRestrictedLaw B φ hφ hβ
    {d | periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆ sosTriangleBall n Θ₁ Θ₂ o r}

/-- The source reference-only error term with an explicit absolute
witness threshold; this threshold is ceil(R r / 1024000). -/
def sosLocalityReferenceError (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (edges : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : ℝ :=
  ∑ x ∈ A, referenceIndicator (sosReferenceWitnessEvent β n Θ₁ Θ₂ x
    ⌈historyRadius β*r/1024000⌉₊ edges)

set_option backward.isDefEq.respectTransparency false in
/-- The TV clause of `prop:sos-conditional-locality`, on the complete
history component carrier. The stronger statement holds on the full
quotient whenever the native coefficient scales are available. -/
theorem sosConditionalLocality_tv_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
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
            C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ)) := by
  obtain ⟨C,c,hC,hc,hest⟩ := sosConnectingUnionEstimate_of_mixedEnvelopes hMixed
  refine ⟨2*(C+1),c,by positivity,hc,?_⟩
  filter_upwards [hest,eventually_ge_atTop sosKernelTemperatureThreshold] with β hest hβ
  obtain ⟨N,hN⟩ := hest
  refine ⟨hβ,N,?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ A o r hA
  let π := sosOverlapFullLaw B φ hφ hβ
  let ρ := sosLocalityRestrictedLaw B φ hφ hβ o r
  let S := sosObservedComponentTypes B φ hφ A
  let E := {p : Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ
      {d | periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆ sosTriangleBall n Θ₁ Θ₂ o r} |
    Overlap.TypeGas.gasSwitchExceptional S p}
  letI localMS : MeasurableSpace (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ
      {d | periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆ sosTriangleBall n Θ₁ Θ₂ o r}) := ⊤
  letI localSing : MeasurableSingletonClass (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ
      {d | periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆ sosTriangleBall n Θ₁ Θ₂ o r}) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hbound := @hN n Θ₁ Θ₂ hn B φ hφ _ _ π ρ localMS localSing A r E
  have hcontain : ∀ p ∈ E, ∃ x ∈ A, ∃ ξ : SosCompleteTwoCopyIndex B φ hφ,
      SosCompletePairOccurs ξ p ∧ x ∈ sosCompleteTwoCopySupport B φ hφ ξ ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ ξ : Set _)).Connected ∧
      ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (sosCompleteTwoCopySupport B φ hφ ξ) := by
    intro p hp
    obtain ⟨ξ,h₁,h₂,hconn,x,hxA,hx,y,hy,hyB⟩ :=
      sosConditionalLocality_exceptionalUnion B φ hφ A (sosTriangleBall n Θ₁ Θ₂ o r) p hp
    refine ⟨x,hxA,ξ,⟨h₁,h₂⟩,hx,hconn,?_⟩
    apply sosConnectionDiameter_ge_radius
    exact sosLocality_ballCrossing_diameter _ A o r hA hxA hx hy hyB
  have hnonneg : 0 ≤ sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ) := by
    apply Finset.sum_nonneg
    intro x hx
    unfold referenceIndicator
    split_ifs <;> norm_num
  have hv : 0 ≤ C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
      sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ) :=
    add_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_nonneg _)) hnonneg
  have htv := @Overlap.TypeGas.localTypeVariation_le_of_measureBound
    (sosOverlapGasCarrier B φ hφ) (sosOverlapGasActivity B φ hφ) _ _ localMS localSing π ρ S _ hv (hbound hcontain)
  apply htv.trans
  apply ENNReal.ofReal_le_ofReal
  have hterm : 0 ≤ (A.card:ℝ)*Real.exp (-c*β^(3/10:ℝ)*r) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  nlinarith

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_tv_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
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
```

Proposition 6.18 [`prop:sos-conditional-locality`]: full conditional law versus the radius-restricted gas; observation half-ball; absolute constants before the temperature tail and periods. The only condition is the exact mixed-envelope Prop. The full physical history mass is proved in `ConditionalLocalityLaws.lean`.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
