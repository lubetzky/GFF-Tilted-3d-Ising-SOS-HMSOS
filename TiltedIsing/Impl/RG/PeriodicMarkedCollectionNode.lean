-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedWitnesses

/-! # Vanishing-rate disjoint and marked collection budgets

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The activity-sum node and the witness count
supply all constants. No count or coefficient estimate is a premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Eq. (4.10) [`eq:disjoint-collection-budget`], with physical
coefficients and an exponent vanishing uniformly over volumes and roots. -/
theorem markedUnionEnvelopes_disjointCollectionBudget_physical :
    ∃ (c η : ℝ) (ε a : ℝ → ℝ), 0 < c ∧ 0 < η ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun β => markedDamping ε β + 2 * a β) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)),
          historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
          (∑ F ∈ periodicMarkedDisjointCollections ρ U,
            ∏ P ∈ F, periodicMarkedEnhancedActivity ρ β hR (c * β ^ (2 / 5 : ℝ)) P) ≤
            Real.exp ((markedDamping ε β + 2 * a β) * U.card) := by
  obtain ⟨c,η,ε,a,hc,hη,hε,ha,h⟩ := markedUnionEnvelopes_activitySum 0 (by norm_num)
  refine ⟨c,η,ε,a,hc,hη,hε,ha,?_,?_⟩
  · simpa only [mul_zero,add_zero] using
      (markedDamping_tendsto_of_rate hε).add (ha.const_mul 2)
  · filter_upwards [h] with β hβ
    obtain ⟨hR,hεβ,hζ,hζ1,hβ⟩ := hβ
    refine ⟨hR,?_⟩
    intro n Θ₁ Θ₂ ρ U hsys
    apply (periodicMarked_disjointCollectionBudget ρ β hR _ _ hζ.le U).trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hβ n Θ₁ Θ₂ ρ hsys).2.2.1
      (Nat.cast_nonneg U.card)]

/-- Eq. (4.11) [`eq:marked-collection-budget`]. The enhanced sum
contains every thin/fat label allocation through expansion of its factors.
The source eβ is `markedCollectionError ε a β` and tends to zero. -/
theorem markedUnionEnvelopes_markedCollectionBudget (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c η : ℝ) (ε a : ℝ → ℝ), 0 < c ∧ 0 < η ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (markedCollectionError ε a) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)), PeriodicBlackAnchored U →
          historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
          periodicMarkedEnhancedInsertion K β ρ hR root s U (c * β ^ (2 / 5 : ℝ)) ≤
            Real.exp (markedCollectionError ε a β * U.card) := by
  obtain ⟨c,η,ε,a,hc,hη,hε,ha,h⟩ := markedUnionEnvelopes_activitySum K hK
  have hBlim : Tendsto historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c,η,ε,a,hc,hη,hε,ha,markedCollectionError_tendsto_of_rates hε ha,?_⟩
  filter_upwards [h,hBlim.eventually (eventually_ge_atTop (Real.exp 1))] with β hβ hB
  obtain ⟨hR,hεβ,hζ,hζ1,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s U hU hsys
  have hblack (W) (hW : W ∈ periodicMarkedWitnessesIn K β root s U) : PeriodicBlackAnchored W :=
    fun e he => hU e (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1 he)
  by_cases hsize : historyBudget β ≤ U.card
  swap
  · have hempty : periodicMarkedWitnessesIn K β root s U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro W hW
      have hmem := (Finset.mem_filter.mp hW).2.1
      have hh := (markedWitnessFamily_properties hmem).1
      rw [periodicTilePattern_card_black (hblack W hW)] at hh
      exact hsize (hh.trans (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1))))
    unfold periodicMarkedEnhancedInsertion
    rw [hempty,Finset.sum_empty]
    exact Real.exp_nonneg _
  have hBone : 1 ≤ historyBudget β := (Real.one_le_exp (by norm_num)).trans hB
  have hBp : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
  have hroot (k : ℕ) (hk : historyBudget β ≤ k) :
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) : ℝ) ≤ Real.exp (ε β * k) := by
    have hkp : 0 < k := by exact_mod_cast hBp.trans_le hk
    exact (hβ n Θ₁ Θ₂ ρ hsys).2.2.2 ⟨k,hkp⟩ root hk
  have hfac := markedWitnessesIn_card_le_of_rootedCount K β n Θ₁ Θ₂ root s
    (periodicTilePattern n Θ₁ Θ₂ U) hBone (ε β) hεβ.le hroot
  rw [periodicTilePattern_card_black hU] at hfac
  have hfac' : ((periodicMarkedWitnessesIn K β root s U).card : ℝ) ≤
      U.card * Real.exp (ε β * U.card) :=
    (Nat.cast_le.mpr (periodicMarkedWitnessesIn_card_le K β root s U hU)).trans hfac
  have hpaid := markedWitnessFactor_le (historyBudget β) U.card (ε β) hB hsize
  apply (periodicMarkedEnhancedInsertion_le_witnessFactor K β ρ hR root s U
    (c * β ^ (2 / 5 : ℝ)) (markedDamping ε β) hζ.le).trans
  apply (mul_le_mul_of_nonneg_right (hfac'.trans hpaid) (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsup := (hβ n Θ₁ Θ₂ ρ hsys).2.2.1
  unfold markedCollectionError
  nlinarith [mul_le_mul_of_nonneg_right hsup (Nat.cast_nonneg U.card)]

end
end TiltedIsing.Impl.RG

/-!
## `markedUnionEnvelopes_disjointCollectionBudget_physical`

```lean
theorem markedUnionEnvelopes_disjointCollectionBudget_physical :
    ∃ (c η : ℝ) (ε a : ℝ → ℝ), 0 < c ∧ 0 < η ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun β => markedDamping ε β + 2 * a β) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (U : Finset (PeriodicTile n Θ₁ Θ₂)),
          historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
          (∑ F ∈ periodicMarkedDisjointCollections ρ U,
            ∏ P ∈ F, periodicMarkedEnhancedActivity ρ β hR (c * β ^ (2 / 5 : ℝ)) P) ≤
            Real.exp ((markedDamping ε β + 2 * a β) * U.card)
```

* Source node: eq. (4.10) [`eq:disjoint-collection-budget`].
* Every connected partial matching U is included; the inequality in fact holds for every finite U.
* cᵗ and cᶠ are actual physical coefficients inside `periodicMarkedEnhancedActivity`.
* `periodicMarkedDisjointCollections` imposes P⊆U and pairwise disjoint triangle supports.
* Each factor is cᵗ(P)exp(Aβ|P|/2)+cᶠ(P).
* Aβ is `c * β ^ (2 / 5 : ℝ)`; ζβ is `markedDamping ε β`.
* The defined physical activity supremum is bounded by the common aβ from the activity-sum node, so its uniform majorant is used on the right.
* The explicit exponent `(ζβ+2aβ)|U|` and its vanishing limit are both conclusions.
* c,η,ε,a are chosen before n,ρ,U; the root and threshold do not enter this sum.
* Taking `ρ = canonicalPeriodicReference fallback` covers every extendable coefficient pattern, including wrapping patterns.
-/

/-!
## `markedUnionEnvelopes_markedCollectionBudget`

```lean
theorem markedUnionEnvelopes_markedCollectionBudget (K: ℝ) (hK: 0 ≤ K):
 ∃ (c η : ℝ) (ε a: ℝ → ℝ), 0 < c ∧ 0 < η ∧
 Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
 Tendsto (markedCollectionError ε a) atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)), PeriodicBlackAnchored U →
 historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
 periodicMarkedEnhancedInsertion K β ρ hR root s U (c * β ^ (2 / 5 : ℝ)) ≤
 Real.exp (markedCollectionError ε a β * U.card)
```

* Source node: eq. (4.11) [`eq:marked-collection-budget`].
* Fixed six-class family: K with hK; physical witnesses are decoded members of the duplicate-free family, filtered by root, threshold and W⊆U.
* Root, threshold and output support: root,s,U, universally quantified after the constants and temperature threshold.
* `PeriodicBlackAnchored U` is the source tile-code validity condition (a tile is encoded at its black endpoint), not a numerical or geometric proof ingredient.
* The inner sum uses support-disjoint patterns, each overlapping W, and the literal reconstruction union W∪⋃P=U.
* Its product expands exactly into all thin/fat label allocations; enhancement is exp((Aβ/2) times thin-labelled tile mass).
* `markedCollectionError ε a β = ζβ + 2aβ + εβ + log(Bβ)/Bβ`, with Bβ=`historyBudget β` and ζβ=`markedDamping ε β`.
* The enhanced sum is at most exp(eβ|U|), with the displayed eβ; `Tendsto ...` is its vanishing clause.
* Physical coefficient and witness-count bounds are discharged by `markedUnionEnvelopes_activitySum`.
* Constants and rates precede n,ρ,root,s,U; the radius/systole inequality is the standing sufficiently-large-volume regime. Noncontractible supports are included.
-/
