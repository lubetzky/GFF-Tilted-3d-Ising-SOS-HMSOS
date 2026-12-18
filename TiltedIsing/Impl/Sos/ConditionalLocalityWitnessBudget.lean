-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessAlternative
public import TiltedIsing.Impl.Sos.ConditionalLocalityMetric

/-! # The low-cost reference event at the connecting-budget radius
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The source flat geometry is used directly. The
normalized integer diameter handles long unions, and the size Bβ of a
fat component handles the bounded short-distance regime.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped Classical
noncomputable section
local instance witnessBudgetTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance witnessBudgetVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The source rounded radius is below its rounded budget at β≥1. -/
theorem sosLocality_radius_le_budget {β : ℝ} (hβ : 1 ≤ β) :
    historyRadius β ≤ historyBudget β := by
  unfold historyRadius historyBudget
  rw [Real.sqrt_eq_rpow]
  exact_mod_cast Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hβ (by norm_num : (1/100:ℝ) ≤ 1/2))

/-- A subpattern of the actual reference has its decoded edge pattern
in that same reference, with no choice of a different containing tiling. -/
theorem sosReferencePattern_subset_edges {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1) :
    (periodicTilePattern n Θ₁ Θ₂ P : Set _) ⊆ sosPhysicalReferenceEdgeSet φ := by
  let F := physicalFootprintReference φ hφ
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,hbt⟩ := hP ht
  refine ⟨b,hb,?_⟩
  rw [← hbt]
  exact (periodicTileEdge_project n Θ₁ Θ₂ b
    ((monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2.1 b hb)).symm

/-- Low thin content forces precisely the event used in the labelled
connecting budget, at its normalized source flat distance. -/
theorem sosLocality_lowCostReferenceEvent_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (D : SosLocalityTwoCopyFamily B φ hφ) (r : ℝ)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ D.union : Set _)).Connected →
      D.thinMass < historyThinThreshold β * D.union.card →
      ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ D.union) →
      x ∈ periodicPatternSupport n Θ₁ Θ₂ D.union →
      sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β * r / 1024000⌉₊
        (sosPhysicalReferenceEdgeSet φ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    sosConditionalLocality_witnessAlternative_of_mixedEnvelopes hMixed] with β hβ hAlt
  obtain ⟨N,hN⟩ := hAlt
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ D r x hconn hthin hd hx
  obtain ⟨hW,hdiam,hevent⟩ := hN n Θ₁ Θ₂ hn B φ hφ D hconn hthin
  let W := periodicTilePattern n Θ₁ Θ₂ D.union
  by_cases hr : r ≤ 16
  · have hU := D.union_subset_reference
    let F := physicalFootprintReference φ hφ
    have hWcard : W.card = D.union.card := periodicTilePattern_card n Θ₁ Θ₂
      (surfacePlaquetteImage φ.1) (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2
      F.matching F.matching_agreement D.union hU
    have hx' : x ∈ TorusPatterns.lozengePatternSupport W := by
      change x ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ D.union)
      rw [periodicTilePattern_support]
      exact hx
    refine ⟨W,hW,?_,Nat.ceil_le.mpr ?_,sosReferencePattern_subset_edges φ hφ D.union hU⟩
    · simpa only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Sym2.mem_toFinset] using hx'
    · have hR := sosLocality_radius_le_budget hβ
      have hB := hW.1
      have hRp : 0 ≤ historyRadius β := by unfold historyRadius; positivity
      have hm := mul_le_mul_of_nonneg_left hr hRp
      nlinarith
  · have hr' := sosCoveredDiameter_ge_of_connectionDiameter
      (periodicPatternSupport n Θ₁ Θ₂ D.union) r (lt_of_not_ge hr) hd
    have hh : r/2/2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) := by
      rw [show r/2/2 = r/4 by ring]
      simpa only [W,periodicTilePattern_support] using hr'
    have he := hevent x (r/2) hx hh
    convert he using 1
    congr 1
    ring

end
end TiltedIsing.Impl.Sos
end

/-!
## Current packet

### `sosLocality_lowCostReferenceEvent_of_mixedEnvelopes`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosLocality_lowCostReferenceEvent_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (D : SosLocalityTwoCopyFamily B φ hφ) (r : ℝ)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ D.union : Set _)).Connected →
      D.thinMass < historyThinThreshold β * D.union.card →
      ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ D.union) →
      x ∈ periodicPatternSupport n Θ₁ Θ₂ D.union →
      sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β * r / 1024000⌉₊
        (sosPhysicalReferenceEdgeSet φ)
```

Source-clause mapping:

* Exact dependency: `SosMixedEnvelopesStatement`.
* Actual two-copy histories and low thin content are retained verbatim.
* Source flat distance is normalized by `sosConnectionDiameter`; its comparison with `r` is proved in `ConditionalLocalityMetric`.
* Conclusion: the same original reference forces the witness event at `ceil(R r / 1024000)`; the small-radius regime is covered by the fat-component size bound.
* This is a helper for the parent locality estimate, not that parent estimate.
-/
