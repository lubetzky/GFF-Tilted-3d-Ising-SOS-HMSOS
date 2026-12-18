-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityAnnealedTV
public import TiltedIsing.Impl.Sos.ConditionalLocalityCovariance

/-! # Annealed covariance under the actual SOS image law
Proposition 6.18 [`prop:sos-conditional-locality`]. Observable sections are allowed to depend on the
physical matching. Their common bounds are the source observable factor.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Complete component states at the consistently rooted physical image. -/
abbrev SosPhysicalImageComponent {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  SosOverlapComponent B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)

/-- Absolute conditional covariance at the actual physical image reference. -/
def sosPhysicalImageCovariance {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hβ : sosKernelTemperatureThreshold ≤ β)
    (F H : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, Finset (SosPhysicalImageComponent B M) → ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  let π := sosOverlapFullLaw B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ
  |Overlap.TypeGas.expectation π (fun X => F M X*H M X) -
    Overlap.TypeGas.expectation π (F M)*Overlap.TypeGas.expectation π (H M)|

set_option backward.isDefEq.respectTransparency false in
/-- The annealed covariance clause of `prop:sos-conditional-locality`,
conditional only on the exact mixed-envelope statement and exact RG tail. -/
theorem sosConditionalLocality_annealedCovariance_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hTail : SosInteractingWitnessTailStatement) :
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
          C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))*u*v := by
  obtain ⟨D,d,hD,hd,hCov⟩ := sosConditionalLocality_covariance_of_mixedEnvelopes hMixed
  have hAvg := sosLocalityAnnealed_of_referenceEnvelope hTail D d hD hd
  intro K hK
  obtain ⟨C,c,βAvg,hC,hc,hAvgK⟩ := hAvg K hK
  obtain ⟨βCov,hCov⟩ := Filter.eventually_atTop.1 hCov
  refine ⟨C,c,max βAvg βCov,hC,hc,?_⟩
  intro β hβ
  have hβAvg : βAvg ≤ β := (le_max_left βAvg βCov).trans hβ
  have hβCov : βCov ≤ β := (le_max_right βAvg βCov).trans hβ
  obtain ⟨hβ,n₁,hN₁⟩ := hCov β hβCov
  obtain ⟨N₂,hN₂⟩ := hAvgK β hβAvg
  refine ⟨hβ,max n₁ N₂,?_⟩
  intro n Θ₁ Θ₂ hn hslope B A A' r hsep F H hF hH u v hu hv hFb hHb
  have hpoint (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      sosPhysicalImageCovariance B hβ F H M ≤
        (D*A.card*Real.exp (-d*β^(3/10:ℝ)*r) +
          D*sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet)*(u*v) := by
    have hh := hN₁ n Θ₁ Θ₂ ((le_max_left _ _).trans hn) B
      (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A A' r hsep
      (F M) (H M) (hF M) (hH M) u v hu hv (hFb M) (hHb M)
    rw [sosPhysicalImageReference_edges M] at hh
    exact hh.trans_eq (by ring)
  have hh := hN₂ n Θ₁ Θ₂ ((le_max_right _ _).trans hn) hslope A r (u*v)
    (sosPhysicalImageCovariance B hβ F H) (mul_nonneg hu hv) hpoint
  exact hh.trans_eq (by ring)

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_annealedCovariance_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hTail : SosInteractingWitnessTailStatement) :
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
```

Proposition 6.18 [`prop:sos-conditional-locality`]: actual physical-image expectation of absolute conditional covariance; matching-dependent observable sections retain common bounds `u,v`; the source bound has their product. Conditions are exactly mixed envelopes and the undelivered interacting witness tail.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
