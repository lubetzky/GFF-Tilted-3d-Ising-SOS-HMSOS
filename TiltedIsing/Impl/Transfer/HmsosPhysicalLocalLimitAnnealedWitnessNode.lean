-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedStationarity

/-! # The annealed displacement-witness node

`eq:annealed-displacement-witness`. The source's uniform square and stationary fixed-site
clauses use one common set of absolute constants. The standing compact
positive slope range is retained, although the bound proved here holds
on every positive-period torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
local instance hmsosAnnealedWitnessReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- `eq:annealed-displacement-witness`: arbitrary reference law followed
by its complete physical fiber, independent uniform physical square,
and fixed-site specialization under joint physical stationarity. -/
theorem hmsosAnnealedDisplacementWitness_node :
    ∃ β₀ C c : ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR : 2 ≤ historyRadius β, ∃ n₀ : ℕ,
        ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
        ∀ ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂), IsProbabilityMeasure ν →
        ∀ r : ℕ, 1 ≤ r → r ≤ (Θ₁ : ℕ) →
          ((hmsosAnnealedDisplacementMass β (hβ₀.trans hβ) ν r).toReal ≤
            C * Real.exp (-c*β*r) +
              (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                hmsosWitnessAlpha β hR ν (witnessBudget β*r)) ∧
          (HmsosAnnealedJointTranslationInvariant β (hβ₀.trans hβ) ν →
            ∀ z : TiltedIsing.Impl.Tetris.Square,
              (hmsosAnnealedDisplacementAt β (hβ₀.trans hβ) ν z r).toReal ≤
                C * Real.exp (-c*β*r) +
                  (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
                    hmsosWitnessAlpha β hR ν (witnessBudget β*r)) := by
  obtain ⟨β₁,hnorm,huniform⟩ := hmsosAnnealedDisplacementWitness_uniform
  let β₀ := max 1 β₁
  have hnorm₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀ :=
    hnorm.trans (le_max_right _ _)
  refine ⟨β₀,50,1/4,hnorm₀,?_,by norm_num,by norm_num,?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  intro K hK β hβ
  obtain ⟨hR,hb⟩ := huniform β ((le_max_right _ _).trans hβ)
  refine ⟨hR,0,?_⟩
  intro n Θ₁ Θ₂ hn hslopes ν hν r hr hrΘ
  have hB : historyBudget β = witnessBudget β := by
    unfold historyBudget witnessBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have he : -β*(r : ℝ)/4 = -(1/4 : ℝ)*β*r := by ring
  have hbound : (hmsosAnnealedDisplacementMass β (hnorm₀.trans hβ) ν r).toReal ≤
      50 * Real.exp (-(1/4 : ℝ)*β*r) +
        (torusArea n Θ₁ Θ₂ : ℝ) / ((n : ℝ)^2) *
          hmsosWitnessAlpha β hR ν (witnessBudget β*r) := by
    simpa only [hB,he] using hb n Θ₁ Θ₂ ν hν r hr hrΘ
  refine ⟨hbound,?_⟩
  intro hstat z
  rw [← hmsosAnnealedDisplacementMass_eq_fixedSite β (hnorm₀.trans hβ) ν hstat z r]
  exact hbound

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — `eq:annealed-displacement-witness`

Lean statement, verbatim:

```lean
theorem hmsosAnnealedDisplacementWitness_node:
 ∃ β₀ C c: ℝ, ∃ hβ₀ : hmsosCompleteFiberNormalizationThreshold ≤ β₀,
 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
 ∀ (K: Set (ℝ × ℝ)), CompactPositiveSlopes K →
 ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∃ hR: 2 ≤ historyRadius β, ∃ n₀ : ℕ,
 ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n: ℕ) →
 (((Θ₁ : ℕ): ℝ)/(n: ℕ), ((Θ₂ : ℕ): ℝ)/(n: ℕ)) ∈ K →
 ∀ ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂), IsProbabilityMeasure ν →
 ∀ r: ℕ, 1 ≤ r → r ≤ (Θ₁ : ℕ) →
 ((hmsosAnnealedDisplacementMass β (hβ₀.trans hβ) ν r).toReal ≤
 C * Real.exp (-c*β*r) +
 (torusArea n Θ₁ Θ₂ : ℝ) / ((n: ℝ)^2) *
 hmsosWitnessAlpha β hR ν (witnessBudget β*r)) ∧
 (HmsosAnnealedJointTranslationInvariant β (hβ₀.trans hβ) ν →
 ∀ z: TiltedIsing.Impl.Tetris.Square,
 (hmsosAnnealedDisplacementAt β (hβ₀.trans hβ) ν z r).toReal ≤
 C * Real.exp (-c*β*r) +
 (torusArea n Θ₁ Θ₂ : ℝ) / ((n: ℝ)^2) *
 hmsosWitnessAlpha β hR ν (witnessBudget β*r))
```

* Absolute constants: `∃ β₀ C c`; their positivity follows immediately
 afterward, before slopes, temperature, periods, reference law or radius.
* Normalization exists in the source low-temperature regime: the
 existential `hβ₀` is proved from unrestricted quotient summability;
 it is not an additional hypothesis on the source law.
* Standing positive slope range: `K`, `CompactPositiveSlopes K`,
 and the two winding ratios in `K`.
* Sufficiently large temperature parameter: `∀ β`, `hβ : β₀ ≤ β`.
* Witness scale: `hR` certifies the predetermined `historyRadius β`;
 it is proved internally, not assumed.
* Large enough periodic volume: `∃ n₀` after temperature and before
 `n Θ₁ Θ₂`, followed by `n₀ ≤ n`. The proof works with `n₀ = 0`.
* Any reference probability law: `ν` and `IsProbabilityMeasure ν`.
 Periodic references carry the full discrete sigma algebra; their
 complete fibers use the actual normalized Boltzmann weights.
* Radius range: `∀ r`, `1 ≤ r`, and `r ≤ Θ₁`.
* Independent uniform physical base square: the first conclusion uses
 `hmsosAnnealedDisplacementMass`, the integral of the complete-fiber
 probability averaged over `Fin n × Fin n`, with normalization `1/n²`.
* Annealed bound: the first inequality has `C exp (-c β r)` plus the
 exact `N₀/n²` multiplier of `hmsosWitnessAlpha`.
* `N₀ = n(n+Θ₁+Θ₂)`: the `torusArea`; `hmsosWitnessAlpha` has
 the exact `2N₀` triangle normalization and includes zero-activity supports.
* `Bβ r`: `witnessBudget β*r`; the proof identifies `historyBudget β`
 with this same source budget using `Real.sqrt_eq_rpow`.
* Translation-invariant joint law: the second conclusion assumes
 `HmsosAnnealedJointTranslationInvariant`, equality on all common-root
 pair events under simultaneous translation and physical rerooting.
* Every fixed physical base square: `∀ z` and the concluding inequality
 for `hmsosAnnealedDisplacementAt`; the constants and witness term are
 exactly those of the uniform-square clause.
* Full periodic fiber: neither the PMF nor either mass has a radius,
 displacement, support, or wrapping cutoff.

The two source clauses use the same proved constants `C = 50`, `c = 1/4`.
The planar allowed-family quenched branch is not registered here; the
periodic bridge suffices for this node. No RG output is used in its proof.
-/
