-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedCounts

/-! # Vanishing numerical rates for arbitrary envelopes

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] and the last sentence of Lemma 4.12 [`lem:marked-union-envelopes`]. The inputs are
exactly the thin/fat coefficient bounds and the six-class fat geometry.
Rooted coefficient counts and collection estimates are derived.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance arbitraryMarkedNumericsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryMarkedNumericsVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Arbitrary-envelope assumptions of Lemma 4.12 [`lem:marked-union-envelopes`], with budgets.
The whole nonempty connected coefficient universe is used; there are no
assumptions on values outside it, where the insertion never evaluates them. -/
structure ArbitraryMarkedInput {n Θ₁ Θ₂ : ℕ+} (K β A E : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : Prop where
  thin_bound : ∀ P ∈ periodicMarkedPatterns ρ, (ct P : ℝ) ≤ Real.exp (-A * P.card)
  fat_bound : ∀ P ∈ periodicMarkedPatterns ρ, (cf P : ℝ) ≤ Real.exp (E * P.card)
  fat_geometry : ∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
    periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂

/-- The source numerical conclusion for arbitrary envelopes, before the
merged-fat geometry/count is attached. Both parts use the literal labels. -/
def ArbitraryMarkedNumericalConclusion {n Θ₁ Θ₂ : ℕ+} (K β c e : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : Prop :=
  arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf 0 =
    arbitraryMarkedThinCoefficient K β ρ root s U ct cf + arbitraryMarkedFatCoefficient K β ρ root s U ct cf ∧
  0 ≤ arbitraryMarkedThinCoefficient K β ρ root s U ct cf ∧
  0 ≤ arbitraryMarkedFatCoefficient K β ρ root s U ct cf ∧
  arbitraryMarkedThinCoefficient K β ρ root s U ct cf ≤ Real.exp (-c * β ^ (3/10:ℝ) * U.card) ∧
  arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≤ Real.exp (e * U.card) ∧
  ((root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨ (U.card:ℝ) < max (s:ℝ) (historyBudget β)) →
    arbitraryMarkedThinCoefficient K β ρ root s U ct cf = 0 ∧
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf = 0)

/-- Empty witness sets force both arbitrary-envelope allocations to vanish. -/
theorem arbitraryMarked_parts_vanish {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (hU : PeriodicBlackAnchored U)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hin : root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
      (U.card:ℝ) < max (s:ℝ) (historyBudget β)) :
    arbitraryMarkedThinCoefficient K β ρ root s U ct cf = 0 ∧
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf = 0 := by
  have he := periodicMarkedWitnessesIn_eq_empty_of_ineligible K β root s U hU hin
  have hl : periodicMarkedLabels K β ρ root s U = ∅ := by
    unfold periodicMarkedLabels
    rw [he]
    exact Finset.sigma_eq_empty.mpr (by simp)
  simp only [arbitraryMarkedThinCoefficient,arbitraryMarkedFatCoefficient,hl,
    Finset.filter_empty,Finset.sum_empty,and_self]

/-- Arbitrary-envelope enhancement bound from the rooted source estimates. -/
theorem arbitraryMarked_collectionBudget_of_rootBounds {n Θ₁ Θ₂ : ℕ+}
    (K β A E a : ℝ) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (hU : PeriodicBlackAnchored U)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hB : Real.exp 1 ≤ historyBudget β)
    (hcount : ∀ (m : ℕ+) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      historyBudget β ≤ (m : ℝ) →
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ m v) : ℝ) ≤ Real.exp (E * (m:ℝ)))
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hr : ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
        ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)) * Real.exp (-ζ * P.card)) ≤ a) :
    arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf A ≤
      Real.exp ((ζ + 2*a + E + Real.log (historyBudget β) / historyBudget β) * U.card) := by
  have hBp : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
  have hBone : 1 ≤ historyBudget β := (Real.one_le_exp (by norm_num)).trans hB
  by_cases hsize : historyBudget β ≤ U.card
  swap
  · have he := periodicMarkedWitnessesIn_eq_empty_of_ineligible K β root s U hU
      (Or.inr ((lt_of_not_ge hsize).trans_le (le_max_right _ _)))
    unfold arbitraryMarkedEnhancedInsertion
    rw [he,Finset.sum_empty]
    exact Real.exp_nonneg _
  have hroot (k : ℕ) (hk : historyBudget β ≤ k) :
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) : ℝ) ≤ Real.exp (E*k) :=
    hcount ⟨k,by exact_mod_cast hBp.trans_le hk⟩ root hk
  have hfac := markedWitnessesIn_card_le_of_rootedCount K β n Θ₁ Θ₂ root s
    (periodicTilePattern n Θ₁ Θ₂ U) hBone E hE hroot
  rw [periodicTilePattern_card_black hU] at hfac
  have hfac' : ((periodicMarkedWitnessesIn K β root s U).card : ℝ) ≤
      U.card * Real.exp (E * U.card) :=
    (Nat.cast_le.mpr (periodicMarkedWitnessesIn_card_le K β root s U hU)).trans hfac
  have hpaid := markedWitnessFactor_le (historyBudget β) U.card E hB hsize
  apply (arbitraryMarkedEnhancedInsertion_le_of_rootBound K β ρ root s U ct cf A a ζ hζ ha
    (fun v => by convert hr v using 1 <;> congr 1 <;> ext P <;> simp only [Finset.mem_filter])).trans
  apply (mul_le_mul_of_nonneg_right (hfac'.trans hpaid) (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- Vanishing numerical envelope bounds, uniformly for all nonnegative
inputs satisfying the source coefficient estimates and six-class geometry. -/
theorem arbitraryMarked_numericalBounds (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (e₀ : ℝ → ℝ) (he₀ : Tendsto e₀ atTop (𝓝 0)) :
    ∃ (η : ℝ) (e : ℝ → ℝ), 0 < η ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)) (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
      PeriodicBlackAnchored U → historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
      ArbitraryMarkedInput K β (c * β ^ (2/5:ℝ)) (e₀ β) ρ ct cf →
      ArbitraryMarkedNumericalConclusion K β (c/4) (e β) ρ root s U ct cf := by
  obtain ⟨C,η,hC,hη,hw⟩ := rootedMarkedWitnesses_uniformEntropy
  let E := fun β => |e₀ β| + markedWitnessUniformRate C η K β
  have hElim : Tendsto E atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using he₀.abs.add (hw K hK).1
  let a := fun β => 4 * Real.exp (-(c * β ^ (2/5:ℝ))/3) +
    4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β)/2)
  have halim : Tendsto a atTop (𝓝 0) := markedActivityMajorant_tendsto 4 c hc
  let e := markedCollectionError E a
  have helim : Tendsto e atTop (𝓝 0) := markedCollectionError_tendsto_of_rates hElim halim
  have hBlim : Tendsto historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0:ℝ)<1/2)
  refine ⟨η,e,hη,helim,?_⟩
  filter_upwards [(hw K hK).2,markedThinRatios_eventually 729 c hc,
    (markedDamping_tendsto_of_rate hElim).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1)),
    hBlim.eventually (eventually_ge_atTop (Real.exp 1)),
    markedThinExponent_of_errorLimit helim hc,eventually_ge_atTop (0:ℝ)]
    with β hw hthin hζ1 hB hthinexp hβ0
  intro n Θ₁ Θ₂ ρ root s U ct cf hU hsys hin
  have hE : 0 ≤ E β := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hζ : 0 < markedDamping E β := by
    unfold markedDamping
    have hBp : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
    positivity
  have hcount (m : ℕ+) (v) (hm : historyBudget β ≤ (m:ℝ)) :
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ m v) : ℝ) ≤ Real.exp (E β * (m:ℝ)) := by
    apply (hw n Θ₁ Θ₂ m v hsys hm).2.trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hfsize (P) (hP : P ∈ periodicMarkedPatterns ρ) (hn : cf P ≠ 0) :
      historyBudget β ≤ P.card := by
    have h := (hin.fat_geometry P hP hn).1
    rw [periodicTilePattern_card_black (arbitraryMarkedPattern_properties ρ hP).1] at h
    exact h
  have hf (P) (hP : P ∈ periodicMarkedPatterns ρ) : (cf P:ℝ) ≤ Real.exp (E β * P.card) :=
    (hin.fat_bound P hP).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Nat.cast_nonneg _)))
  have ha : 0 ≤ a β := by dsimp [a]; positivity
  have hr (v) : (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
      ((ct P:ℝ)*Real.exp ((c*β^(2/5:ℝ))*P.card/2)+(cf P:ℝ))*Real.exp (-markedDamping E β*P.card)) ≤ a β := by
    have hb := arbitraryMarkedRootActivity_le_of_coefficientBounds ρ ct cf
      (c*β^(2/5:ℝ)) (historyBudget β) 729 (E β) (markedDamping E β)
      (by norm_num) (by unfold historyBudget; positivity) hE hζ hζ1
      (by unfold markedDamping; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))])
      hthin.1 hthin.2 v hin.thin_bound hf hfsize (fun m => by convert arbitraryMarked_thinCount ρ ct v m using 1 <;> congr 3 <;> ext P <;> simp only [Finset.mem_filter])
      (fun m => by convert arbitraryMarked_fatCount_of_witnessCount K β (E β) ρ cf hin.fat_geometry hcount v m using 1 <;> congr 3 <;> ext P <;> simp only [Finset.mem_filter])
    apply hb.trans
    have ht := markedDamping_tail_bound_of_nonneg (historyBudget β) (E β)
      ((Real.exp_pos 1).trans_le hB) hE
    dsimp [a]
    change (markedDamping E β)⁻¹ * Real.exp (-markedDamping E β * historyBudget β/2) ≤ _ at ht
    nlinarith [Real.exp_nonneg (-(c*β^(2/5:ℝ))/3)]
  have hb := arbitraryMarked_collectionBudget_of_rootBounds K β (c*β^(2/5:ℝ)) (E β) (a β)
    hE ha ρ root s U hU ct cf hB hcount (markedDamping E β) hζ.le hr
  have hA : 0 ≤ c*β^(2/5:ℝ) := mul_nonneg hc.le (Real.rpow_nonneg hβ0 _)
  obtain ⟨hs,ht0,hf0,ht,hf⟩ := arbitraryMarked_split_of_enhancedBound K β ρ root s U ct cf
    (c*β^(2/5:ℝ)) (e β) hA hb
  refine ⟨hs,ht0,hf0,ht.trans ?_,hf,arbitraryMarked_parts_vanish K β ρ root s U hU ct cf⟩
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hthinexp (Nat.cast_nonneg U.card)
  nlinarith

end
end TiltedIsing.Impl.RG
end
