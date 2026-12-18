-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityImageAveraging
public import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference

/-! # Annealed TV locality under the physical SOS image law
Proposition 6.18 [`prop:sos-conditional-locality`]. The conditional TV is evaluated at the consistently
rooted lift of the actual matching, and averaged with its full SOS fiber weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.QuotientBudget Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual conditional TV at the volume-selected physical image reference. -/
def sosPhysicalImageLocalTV {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hβ : sosKernelTemperatureThreshold ≤ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  (Overlap.TypeGas.localTypeVariation (sosOverlapFullLaw B φ hφ hβ)
    (sosLocalityRestrictedLaw B φ hφ hβ o r) (sosObservedComponentTypes B φ hφ A)).toReal

set_option backward.isDefEq.respectTransparency false in
/-- The averaged TV clause of `prop:sos-conditional-locality` under
exactly the mixed-envelope dependency and the exact undelivered RG tail. -/
theorem sosConditionalLocality_annealedTV_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hTail : SosInteractingWitnessTailStatement) :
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
          C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r)) := by
  obtain ⟨D,d,hD,hd,hTV⟩ := sosConditionalLocality_tv_of_mixedEnvelopes hMixed
  have hAvg := sosLocalityAnnealed_of_referenceEnvelope hTail D d hD hd
  intro K hK
  obtain ⟨C,c,βAvg,hC,hc,hAvgK⟩ := hAvg K hK
  obtain ⟨βTV,hTV⟩ := Filter.eventually_atTop.1 hTV
  refine ⟨C,c,max βAvg βTV,hC,hc,?_⟩
  intro β hβ
  have hβAvg : βAvg ≤ β := (le_max_left βAvg βTV).trans hβ
  have hβTV : βTV ≤ β := (le_max_right βAvg βTV).trans hβ
  have hTVβ := hTV β hβTV
  have hAvgβ := hAvgK β hβAvg
  obtain ⟨hβ,N₁,hN₁⟩ := hTVβ
  obtain ⟨N₂,hN₂⟩ := hAvgβ
  refine ⟨hβ,max N₁ N₂,?_⟩
  intro n Θ₁ Θ₂ hn hslope B A o r hA
  have hpoint (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      sosPhysicalImageLocalTV B hβ A o r M ≤
        (D*A.card*Real.exp (-d*β^(3/10:ℝ)*r) +
          D*sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet)*1 := by
    rw [mul_one,← sosPhysicalImageReference_edges M]
    have hh := hN₁ n Θ₁ Θ₂ ((le_max_left _ _).trans hn) B
      (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) A o r hA
    have herror : 0 ≤ sosLocalityReferenceError β n Θ₁ Θ₂ A r
        (sosPhysicalReferenceEdgeSet (sosPhysicalImageReference M)) := by
      apply Finset.sum_nonneg
      intro x hx
      unfold referenceIndicator
      split_ifs <;> norm_num
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg
        (mul_nonneg (mul_nonneg hD.le (Nat.cast_nonneg _)) (Real.exp_nonneg _))
        (mul_nonneg hD.le herror)))
  simpa only [mul_one] using hN₂ n Θ₁ Θ₂ ((le_max_right _ _).trans hn) hslope
    A r 1 (sosPhysicalImageLocalTV B hβ A o r) (by norm_num) hpoint

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_annealedTV_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement) (hTail: SosInteractingWitnessTailStatement):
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

Proposition 6.18 [`prop:sos-conditional-locality`]: actual physical-image expectation of conditional TV; the compact slope set is fixed before the annealed constants and temperature threshold, as required; both source exponential terms. Conditions are exactly mixed envelopes and the undelivered interacting witness tail.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
