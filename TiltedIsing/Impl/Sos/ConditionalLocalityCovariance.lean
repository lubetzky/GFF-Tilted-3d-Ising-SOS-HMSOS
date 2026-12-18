-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityTV

/-! # Covariance locality for complete SOS history components
Proposition 6.18 [`prop:sos-conditional-locality`]; the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The observables depend on the
full component types; all source defect and spin-change data are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface.QuotientBudget MeasureTheory Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance covarianceTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
/-- A covariance connection contains one actual connected union meeting
both observation regions, and separately prescribed present collections. -/
theorem sosConditionalLocality_covarianceUnion {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (p : Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ Set.univ)
    (hp : Overlap.TypeGas.covarianceEvent (sosObservedComponentTypes B φ hφ A)
      (sosObservedComponentTypes B φ hφ A') p) :
    ∃ ξ : SosCompleteTwoCopyIndex B φ hφ, SosCompletePairOccurs ξ p ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ ξ : Set _)).Connected ∧
      ∃ x ∈ A, x ∈ sosCompleteTwoCopySupport B φ hφ ξ ∧
        ∃ y ∈ A', y ∈ sosCompleteTwoCopySupport B φ hφ ξ := by
  obtain ⟨b,hbA,hbSel⟩ := hp
  obtain ⟨hbU,a,haA,hab⟩ := Finset.mem_filter.mp hbSel
  let q : SosCompleteTwoCopyIndex B φ hφ := (p.1.1,p.2.1)
  have haU := Overlap.TypeGas.reachable_mem_present (G := sosOverlapGasCarrier B φ hφ) _ hbU hab.symm
  let C := Overlap.TypeGas.presentComponent (G := sosOverlapGasCarrier B φ hφ) (q.1.1 ∪ q.2.1) a
  have haC : a ∈ C := Finset.mem_filter.mpr
    ⟨haU,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hbC : b ∈ C := Finset.mem_filter.mpr ⟨hbU,
    SimpleGraph.ConnectedComponent.sound hab.symm⟩
  obtain ⟨x,hxa,hxA⟩ := Finset.not_disjoint_iff.mp haA
  obtain ⟨y,hyb,hyA⟩ := Finset.not_disjoint_iff.mp hbA
  exact ⟨sosCompletePresentComponent B φ hφ q a,⟨Finset.inter_subset_left,Finset.inter_subset_left⟩,
    sosCompletePresentComponent_connected B φ hφ q a haU,x,hxA,
    sosCompletePresentComponent_contains B φ hφ q a a haC hxa,y,hyA,
    sosCompletePresentComponent_contains B φ hφ q a b hbC hyb⟩

set_option backward.isDefEq.respectTransparency false in
/-- The conditional covariance clause of `prop:sos-conditional-locality`
for arbitrary bounded observables of the complete history component lists. -/
theorem sosConditionalLocality_covariance_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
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
            C*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ))*K*J := by
  obtain ⟨C,c,hC,hc,hest⟩ := sosConnectingUnionEstimate_of_mixedEnvelopes hMixed
  refine ⟨2*(C+1),c,by positivity,hc,?_⟩
  filter_upwards [hest,eventually_ge_atTop sosKernelTemperatureThreshold] with β hest hβ
  obtain ⟨N,hN⟩ := hest
  refine ⟨hβ,N,?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ A A' r hsep F H hF hH K J hK hJ hFb hHb π
  let S := sosObservedComponentTypes B φ hφ A
  let S' := sosObservedComponentTypes B φ hφ A'
  let E := {p : Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ Set.univ |
    Overlap.TypeGas.covarianceEvent S S' p}
  letI localMS : MeasurableSpace (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ Set.univ) := ⊤
  letI localSing : MeasurableSingletonClass (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ Set.univ) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hbound := @hN n Θ₁ Θ₂ hn B φ hφ _ _ π π localMS localSing A r E
  have hcontain : ∀ p ∈ E, ∃ x ∈ A, ∃ ξ : SosCompleteTwoCopyIndex B φ hφ,
      SosCompletePairOccurs ξ p ∧ x ∈ sosCompleteTwoCopySupport B φ hφ ξ ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ ξ : Set _)).Connected ∧
      ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (sosCompleteTwoCopySupport B φ hφ ξ) := by
    intro p hp
    obtain ⟨ξ,hocc,hconn,x,hxA,hx,y,hyA,hy⟩ := sosConditionalLocality_covarianceUnion B φ hφ A A' p hp
    refine ⟨x,hxA,ξ,hocc,hx,hconn,?_⟩
    apply sosConnectionDiameter_ge_radius
    have hd := sosLocality_separatedUnion_diameter _ A A' r hsep hxA hx hyA hy
    have hd0 : 0 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (sosCompleteTwoCopySupport B φ hφ ξ) := Metric.diam_nonneg
    linarith
  have hnonneg : 0 ≤ sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ) := by
    apply Finset.sum_nonneg
    intro x hx
    unfold referenceIndicator
    split_ifs <;> norm_num
  have hv : 0 ≤ C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
      sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ) :=
    add_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_nonneg _)) hnonneg
  have hprob := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound hcontain)).trans_eq
    (ENNReal.toReal_ofReal hv)
  have hs := Overlap.TypeGas.switchingCovariance π S S' F H hF hH K J hK hJ hFb hHb
  have he := @Overlap.TypeGas.pairLaw_event_toReal (sosOverlapGasCarrier B φ hφ)
    (sosOverlapGasActivity B φ hφ) _ _ localMS localSing π π E
  change ((Overlap.TypeGas.pairLaw π π).toMeasure E).toReal =
    (∑' p,if Overlap.TypeGas.covarianceEvent S S' p then Overlap.TypeGas.pairProbability π π p else 0) at he
  rw [← he] at hs
  apply hs.trans
  have hterm : 0 ≤ (A.card:ℝ)*Real.exp (-c*β^(3/10:ℝ)*r) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hfactor : 2*(C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
      sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ)) ≤
      2*(C+1)*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
        2*(C+1)*sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ) := by
    nlinarith only [hterm,mul_nonneg hC.le hnonneg]
  calc
    _ ≤ 2*K*J*(C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
        sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ)) :=
      mul_le_mul_of_nonneg_left hprob (mul_nonneg (mul_nonneg (by norm_num) hK) hJ)
    _ = (2*(C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
        sosLocalityReferenceError β n Θ₁ Θ₂ A r (sosPhysicalReferenceEdgeSet φ)))*K*J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hK) hJ

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_covariance_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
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
```

Proposition 6.18 [`prop:sos-conditional-locality`]: bounded functions of the complete local component lists, separated covered regions, and the same conditional error times the two observable bounds. The only condition is the exact mixed-envelope Prop.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
