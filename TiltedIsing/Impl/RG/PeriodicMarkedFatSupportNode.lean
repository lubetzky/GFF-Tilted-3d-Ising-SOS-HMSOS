-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatCount

/-! # Geometry and rooted count of merged-fat supports

The proof of Lemma 4.12 [`lem:marked-union-envelopes`], `lem:marked-union-envelopes#fat-support-count`.
The geometric family, fatness, and count are derived from a contributing
summand of the actual insertion coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Increasing the permitted boundary area preserves torus fatness. -/
theorem markedIsFatTorus_mono {n Θ₁ Θ₂ : ℕ+}
    {W : Set (FlatDiagonalTorus n Θ₁ Θ₂)} {ε ε' r : {x : ℝ // 0 < x}}
    (h : IsFatTorus n Θ₁ Θ₂ W ε r) (he : ε.val ≤ ε'.val) :
    IsFatTorus n Θ₁ Θ₂ W ε' r := by
  obtain ⟨F,E,hW,hF,hE⟩ := h
  exact ⟨F,E,hW,hF,hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl)⟩

/-- Geometry and rooted entropy of the actual merged-fat supports,
including the unrestricted thin-support count (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedUnionEnvelopes_fatSupportCount (K : ℝ) (hK : 0 ≤ K) :
    ∃ (K' c : ℝ) (ε : ℝ → ℝ), 0 ≤ K' ∧ 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      (∀ m : ℕ+, Finite (rootedPeriodicMarkedFatSupports K β ρ hR root s m) ∧
        (Nat.card (rootedPeriodicMarkedFatSupports K β ρ hR root s m) : ℝ) ≤
          Real.exp (ε β * (m : ℝ))) ∧
      (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
        (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729 ^ m) ∧
      (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset (PeriodicTile n Θ₁ Θ₂)),
        (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
        periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily K' β n Θ₁ Θ₂ ∧
        ∃ (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
          IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
            ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) := by
  obtain ⟨K',c₁,hK',hc₁,hp⟩ := periodicMarkedFatCoefficient_mem_markedWitnessFamily K hK
  obtain ⟨c₂,ε₂,hc₂,hε₂,hcount⟩ := periodicMarkedFatSupports_uniformEntropy K hK
  obtain ⟨c₃,ε₃,hc₃,hε₃,hfat⟩ := periodicMarkedFatCoefficient_isFatTorus K hK
  let ε := fun β => |ε₂ β| + |ε₃ β|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using hε₂.abs.add hε₃.abs
  refine ⟨K',min c₁ (min c₂ c₃),ε,hK',lt_min hc₁ (lt_min hc₂ hc₃),hε,?_⟩
  filter_upwards [hp,hcount,hfat] with β hp hc hf
  obtain ⟨hR,hp⟩ := hp
  obtain ⟨_,hc⟩ := hc
  obtain ⟨_,hf⟩ := hf
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s hsys
  have hs₁ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_left c₁ (min c₂ c₃))
    (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hs₂ := hsys.trans (mul_le_mul_of_nonneg_right
    ((min_le_right c₁ (min c₂ c₃)).trans (min_le_left c₂ c₃)) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hs₃ := hsys.trans (mul_le_mul_of_nonneg_right
    ((min_le_right c₁ (min c₂ c₃)).trans (min_le_right c₂ c₃)) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  refine ⟨?_,fun m => rootedPeriodicMarkedSupports_count _ root m,?_⟩
  · intro m
    obtain ⟨hfin,hb⟩ := hc n Θ₁ Θ₂ ρ root s m hs₂
    refine ⟨hfin,hb.trans (Real.exp_le_exp.mpr ?_)⟩
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro φ U hU hconn hne
    refine ⟨hp n Θ₁ Θ₂ φ ρ root s U hU hconn hs₁ hne,?_⟩
    obtain ⟨he,hr,hf⟩ := hf n Θ₁ Θ₂ φ ρ root s U hU hs₃ hne
    have hle : ε₃ β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    exact ⟨he.trans_le hle,hr,markedIsFatTorus_mono hf hle⟩

end
end TiltedIsing.Impl.RG
end

/-!
## `markedUnionEnvelopes_fatSupportCount`

```lean
theorem markedUnionEnvelopes_fatSupportCount (K: ℝ) (hK: 0 ≤ K):
 ∃ (K' c: ℝ) (ε : ℝ → ℝ), 0 ≤ K' ∧ 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 (∀ m: ℕ+, Finite (rootedPeriodicMarkedFatSupports K β ρ hR root s m) ∧
 (Nat.card (rootedPeriodicMarkedFatSupports K β ρ hR root s m): ℝ) ≤
 Real.exp (ε β * (m: ℝ))) ∧
 (∀ m: ℕ, Nat.card (rootedPeriodicMarkedSupports
 (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729 ^ m) ∧
 (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (U: Finset (PeriodicTile n Θ₁ Θ₂)),
 (U: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U: Set _)).Connected →
 periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily K' β n Θ₁ Θ₂ ∧
 ∃ (hε : 0 < ε β) (hr: 0 < historyRadius β / 2),
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U: Set _)
 ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩)
```

* Source witness family: fixed K ≥ 0 with the enlarged remainder.
* Quantifier order: K',c,ε precede beta, periods, reference choices, root and size threshold.
* Large-beta and large-volume regimes: eventual beta and the explicit radius/systole condition.
* Vanishing rooted rate: Tendsto ε atTop (𝓝 0).
* Count actual merged-fat patterns of each positive size: first universal conjunct;
 the carrier existentially quantifies containing references, hence counts each U once.
* Unrestricted rooted thin count: second conjunct, with absolute constant C₀ = 729.
* U's source carrier: a connected pattern contained in a physical reference tiling.
* Choose a contributing fat summand: nonzero coefficient, discharged internally by extraction.
* Six-class union geometry: markedWitnessFamily K', with fixed enlarged constants.
* Fatness: IsFatTorusPattern with error εβ and radius Rβ/2, proved positivity outputs.
* Noncontractible supports: every counted carrier and geometric conclusion is on the torus;
 there is no contractibility or small-diameter premise.
-/
