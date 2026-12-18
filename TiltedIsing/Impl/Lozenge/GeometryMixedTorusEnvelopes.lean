-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMixedNumerics
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicUniformEntropy

/-! # The complete periodic mixed-envelope clause

Proposition 3.12 [`prop:mixed-envelopes`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Coefficients sum actual periodic
HMSOS fibers. Geometry and rooted enumeration count the actual patterns,
with references and decompositions existential rather than extra labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section

/-- All source conclusions for a fixed inverse temperature, uniformly
in every positive physical torus (Proposition 3.12 [`prop:mixed-envelopes`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def MixedTorusConclusions (β c C D : ℝ) (C₀ : ℕ) (ε : ℝ)
    (hR : 2 ≤ historyRadius β) (hε : 0 < ε) (hr : 0 < historyRadius β / 2) : Prop :=
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
    periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β)
      (historyBudget β) (historyLength β) (historyRadius β) hR P =
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P +
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ∧
    periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
      (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
      ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
    periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
      (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
    (((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ 0 →
      historyBudget β ≤ P.card ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
          ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
    (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).ncard ≤ C₀ ^ s) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
    (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
      ((rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
        Real.exp ((ε + D / flatTorusSystole n Θ₁ Θ₂) * s))

/-- `prop:mixed-envelopes#torus-clause`, the proof of Proposition 3.12 [`prop:mixed-envelopes`].
All periods and references follow the common constants and threshold. -/
theorem mixedEnvelopes_torusClause :
    ∃ (c C D : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 0 < D ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
        ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
          MixedTorusConclusions β c C D C₀ (ε β) hR hε hr := by
  obtain ⟨c,C,β₀,hc,hC,hnum⟩ := mixedEnvelopes_torusNumericalBounds
  obtain ⟨D,ε,hD,hlim,hgeom⟩ := mixedEnvelopes_torusGeometryEntropy_uniform
  obtain ⟨C₀,hC₀,hthin⟩ := mixedEnvelopes_torusThinCount
  refine ⟨c,C,D,C₀,ε,hc,hC,hD,by omega,hlim,?_⟩
  filter_upwards [hgeom,eventually_ge_atTop β₀] with β hβ hβ₀
  obtain ⟨hR,hε,hr,hβ⟩ := hβ
  refine ⟨hR,hε,hr,?_,?_,?_⟩
  · intro n Θ₁ Θ₂ φ P
    have hn := hnum β hβ₀ n Θ₁ Θ₂ φ hR P
    exact ⟨(mixedEnvelopes_summandSplit φ (periodicHmsosDefectActivity φ β)
      (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P).2,
      hn.1,hn.2,(hβ n Θ₁ Θ₂).1 φ (periodicHmsosDefectActivity φ β) P⟩
  · exact hthin β hR
  · intro n Θ₁ Θ₂
    exact (hβ n Θ₁ Θ₂).2

end
end TiltedIsing.Impl.Lozenge
