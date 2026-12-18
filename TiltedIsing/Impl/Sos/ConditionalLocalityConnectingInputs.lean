-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityUnionFiberBudget
public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry
public import TiltedIsing.Impl.Sos.ConditionalLocalityRate
public import TiltedIsing.Impl.Sos.OverlapGasEnhancedWeight

/-! # Connecting-union inputs on the exact physical two-copy index
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Thin costs, deletion envelopes, exact union fibers,
and reference-only low-cost events use one common full-history carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance connectingInputsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- The physical envelope of two specified complete collections. -/
def sosCompleteTwoCopyWeight (p : SosCompleteTwoCopyIndex B φ hφ) : ℝ :=
  Overlap.TypeGas.specifiedPairWeight (sosOverlapGasActivity B φ hφ) p

set_option backward.isDefEq.respectTransparency false in
/-- The enhanced full-history weight uses exactly its actual thin cost. -/
theorem sosCompleteTwoCopyEnhancedWeight_eq (A : ℝ) (p : SosCompleteTwoCopyIndex B φ hφ) :
    sosCompleteTwoCopyEnhancedWeight B φ hφ A p =
      ENNReal.ofReal (Real.exp ((A/2)*sosCompleteTwoCopyThinSize B φ hφ p)) *
        ENNReal.ofReal (sosCompleteTwoCopyWeight B φ hφ p) := by
  have he (d : SosOverlapComponent B φ hφ) :
      sosEnhancedComponentActivity B φ hφ A d =
        (sosOverlapGasActivity B φ hφ d : ENNReal) *
          ENNReal.ofReal (Real.exp ((A/2)*sosComponentThinSize B φ hφ d)) := by
    unfold sosEnhancedComponentActivity sosOverlapGasActivity
    simp only [ENNReal.ofReal,Real.toNNReal_of_nonneg (Real.exp_nonneg _)]
    congr 3
    ring
  unfold sosCompleteTwoCopyEnhancedWeight
  simp_rw [he]
  exact Overlap.TypeGas.enhancedPairWeight _ _ _ p

set_option backward.isDefEq.respectTransparency false in
/-- Low thin content on an exact triangle-union index forces the actual
reference witness event used in the connecting-union budget. -/
theorem sosCompleteTwoCopy_lowCostReferenceEvent_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (p : SosCompleteTwoCopyIndex B φ hφ) (r : ℝ)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ p : Set _)).Connected →
      sosCompleteTwoCopyThinSize B φ hφ p <
        (historyThinThreshold β/2)*(sosCompleteTwoCopySupport B φ hφ p).card →
      ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (sosCompleteTwoCopySupport B φ hφ p) →
      x ∈ sosCompleteTwoCopySupport B φ hφ p →
      sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β*r/1024000⌉₊
        (sosPhysicalReferenceEdgeSet φ) := by
  filter_upwards [sosLocality_lowCostReferenceEvent_of_mixedEnvelopes hMixed] with β h
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ p r x hconn hthin hd hx
  let D := sosCompleteTwoCopySource B φ hφ p
  have hU : D.union = sosCompleteTwoCopyTiles B φ hφ p := sosCompleteTwoCopySource_union B φ hφ p
  have hq : D.thinMass = sosCompleteTwoCopyThinSize B φ hφ p := sosCompleteTwoCopySource_thinSize B φ hφ p
  apply hN n Θ₁ Θ₂ hn B φ hφ D r x
  · rw [hU]
    exact hconn
  · rw [hq,hU]
    have hc := TiltedIsing.Impl.RG.periodicPatternSupport_card_le (sosCompleteTwoCopyTiles B φ hφ p)
    have hcR : ((sosCompleteTwoCopySupport B φ hφ p).card : ℝ) ≤
        2*(sosCompleteTwoCopyTiles B φ hφ p).card := by exact_mod_cast hc
    have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg B.betaPositive.le _
    nlinarith
  · simpa only [hU,sosCompleteTwoCopySupport] using hd
  · simpa only [hU,sosCompleteTwoCopySupport] using hx

end
end TiltedIsing.Impl.Sos
end
