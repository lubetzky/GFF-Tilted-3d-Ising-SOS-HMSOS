-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputPeriodicSelection
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode
public import TiltedIsing.Impl.RG.ArbitraryMarkedCollections
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalMarkedEnvelopes

/-! # Enhanced two-copy SOS collection budget
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Expanding each enhanced activity sums its actual
thin/fat labels; the two independent finite collection sums multiply. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance t108TwoCopyBudgetInstance1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance t108TwoCopyBudgetInstance2 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The two-copy enhanced labelled sum, after distributively summing each
thin/fat label. Both copies range independently over disjoint collections
inside U, with no connection or union restriction (eq. (6.13) [`eq:sos-two-copy-budget`]). -/
def sosTwoCopyEnhancedSum {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A : ℝ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  ∑ F ∈ periodicMarkedDisjointCollections ρ U,
    ∑ G ∈ periodicMarkedDisjointCollections ρ U,
      (∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))) *
      ∏ P ∈ G, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))

/-- Independent copies square the one-copy source bound. -/
theorem sosTwoCopyEnhancedSum_le_of_rootBound {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A a ζ : ℝ)
    (ha : 0 ≤ a) (hζ : 0 ≤ ζ)
    (hr : ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
      ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)) * Real.exp (-ζ * P.card)) ≤ a)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosTwoCopyEnhancedSum ρ ct cf A U ≤ Real.exp ((2 * ζ + 4 * a) * U.card) := by
  let w := fun P => (ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)
  have hw P : 0 ≤ w P := by dsimp [w]; positivity
  have hb := arbitraryMarked_disjointCollectionBudget_of_rootBound ρ w a ζ hζ hw ha
    (by intro v; convert hr v using 1 <;> congr 1 <;> ext P <;> simp only [Finset.mem_filter]) U
  have hs : 0 ≤ ∑ F ∈ periodicMarkedDisjointCollections ρ U, ∏ P ∈ F, w P :=
    Finset.sum_nonneg (fun F _ => Finset.prod_nonneg fun P _ => hw P)
  calc
    _ = (∑ F ∈ periodicMarkedDisjointCollections ρ U, ∏ P ∈ F, w P) *
        (∑ F ∈ periodicMarkedDisjointCollections ρ U, ∏ P ∈ F, w P) := by
      simp only [sosTwoCopyEnhancedSum, Finset.mul_sum, Finset.sum_mul, w]
      exact Finset.sum_comm
    _ ≤ Real.exp ((ζ + 2*a)*U.card) * Real.exp ((ζ + 2*a)*U.card) := mul_self_le_mul_self hs hb
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Conditional helper for `eq:sos-two-copy-budget`, with its parameters
chosen in the source regime. Complete coefficient sums enter the activities;
no unsummed history label or activity-budget premise remains. -/
theorem sosTwoCopyBudget_of_mixedEnvelopes (_hMixed : SosMixedEnvelopesStatement) :
    ∃ (c : ℝ) (η ζ a : ℝ → ℝ), 0 < c ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto ζ atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ β, ζ β = 4 * η β + (Real.sqrt (historyBudget β))⁻¹) ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      sosTwoCopyEnhancedSum (fun _ => physicalFootprintReference φ hφ)
        (fun P => (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toNNReal)
        (fun P => (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toNNReal)
        (c * β^(2/5:ℝ)) U ≤ Real.exp ((2 * ζ β + 4 * a β) * U.card) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosSelectedPeriodicParts_bounds
  obtain ⟨η₀, e, hη₀, he, hfam⟩ := sosMarkedInput_familyProperties_node
  let η := fun β => |e β| + |C * Real.exp (-β/64)|
  have hη : Tendsto η atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<64))).const_mul C
    simpa only [η, neg_div, mul_zero, Function.comp_def, id_eq, abs_zero, add_zero] using he.abs.add hh.abs
  let c : ℝ := 1/8
  let a := fun β => 4 * Real.exp (-(c * β^(2/5:ℝ))/3) +
    4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β)/2)
  have ha : Tendsto a atTop (𝓝 0) := markedActivityMajorant_tendsto 4 c (by norm_num [c])
  have hBlim : Tendsto historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0:ℝ)<1/2)
  refine ⟨c, η, markedDamping η, a, by norm_num [c], hη,
    markedDamping_tendsto_of_rate hη, ha, fun β => rfl, ?_⟩
  filter_upwards [hb, hfam, markedThinRatios_eventually 729 c (by norm_num [c]),
    (markedDamping_tendsto_of_rate hη).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1)),
    hBlim.eventually (eventually_ge_atTop (Real.exp 1))] with β hb hfam hthin hζ1 hB
  obtain ⟨hη₀, hr, N, hN⟩ := hfam
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ B U
  let ρ := fun _ : Finset (PeriodicTile n Θ₁ Θ₂) => physicalFootprintReference φ hφ
  let ct := fun P => (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toNNReal
  let cf := fun P => (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toNNReal
  have hbound := hb.2 n Θ₁ Θ₂ (fun _ => some (⟨φ, hφ, B⟩ : SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
  have hE : 0 ≤ η β := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hζ : 0 < markedDamping η β := by
    unfold markedDamping
    have hBp : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
    positivity
  have ht P (_ : P ∈ periodicMarkedPatterns ρ) : (ct P : ℝ) ≤ Real.exp (-(c*β^(2/5:ℝ))*P.card) := by
    change (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toReal ≤ _
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound P).1
    have ht' : (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toReal ≤
        Real.exp (-(1/4:ℝ)*β^(2/5:ℝ)*P.card) := by
      simpa only [sosSelectedPeriodicParts, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hh
    apply ht'.trans
    apply Real.exp_le_exp.mpr
    dsimp [c]
    nlinarith [mul_nonneg (Real.rpow_nonneg B.betaPositive.le (2/5:ℝ)) (Nat.cast_nonneg P.card)]
  have hf P (_ : P ∈ periodicMarkedPatterns ρ) : (cf P : ℝ) ≤ Real.exp (η β * P.card) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound P).2.1
    change (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toReal ≤ _
    apply (hh.trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Nat.cast_nonneg _)
  have hgeom P (_ : P ∈ periodicMarkedPatterns ρ) (hp : cf P ≠ 0) :
      periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂ := by
    apply (hN n Θ₁ Θ₂ hn).1 φ hφ B P
    intro hz
    exact hp (by dsimp [cf]; rw [hz]; rfl)
  have hfsize P (hP : P ∈ periodicMarkedPatterns ρ) (hp : cf P ≠ 0) : historyBudget β ≤ P.card := by
    have hh := (hgeom P hP hp).1
    rw [periodicTilePattern_card_black (arbitraryMarkedPattern_properties ρ hP).1] at hh
    exact hh
  have hcount (m : ℕ+) (v) (hm : historyBudget β ≤ (m:ℝ)) :
      (Nat.card (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ m v) : ℝ) ≤ Real.exp (η β*(m:ℝ)) := by
    apply ((hN n Θ₁ Θ₂ hn).2.2 v m hm).2.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Nat.cast_nonneg _)
  apply sosTwoCopyEnhancedSum_le_of_rootBound ρ ct cf _ (a β) (markedDamping η β) (by dsimp [a]; positivity) hζ.le
  intro v
  have hh := arbitraryMarkedRootActivity_le_of_coefficientBounds ρ ct cf
    (c*β^(2/5:ℝ)) (historyBudget β) 729 (η β) (markedDamping η β)
    (by norm_num) (by unfold historyBudget; positivity) hE hζ hζ1
    (by unfold markedDamping; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))])
    hthin.1 hthin.2 v ht hf hfsize
    (fun m => by convert arbitraryMarked_thinCount ρ ct v m using 1 <;> congr 3 <;> ext P <;> simp only [Finset.mem_filter])
    (fun m => by convert arbitraryMarked_fatCount_of_witnessCount sosMarkedWitnessConstant β (η β) ρ cf hgeom hcount v m using 1 <;> congr 3 <;> ext P <;> simp only [Finset.mem_filter])
  refine le_trans hh ?_
  have htail := markedDamping_tail_bound_of_nonneg (historyBudget β) (η β)
    ((Real.exp_pos 1).trans_le hB) hE
  dsimp [a]
  change (markedDamping η β)⁻¹ * Real.exp (-markedDamping η β * historyBudget β/2) ≤ _ at htail
  nlinarith [Real.exp_nonneg (-(c*β^(2/5:ℝ))/3)]

end
end TiltedIsing.Impl.Sos
end

/-!
## `eq:sos-two-copy-budget`

Source: the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. All statements are verbatim in the module namespace and section context.

```lean
def sosTwoCopyEnhancedSum {n Θ₁ Θ₂ : ℕ+}
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (ct cf: Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A: ℝ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)): ℝ
```

```lean
theorem sosTwoCopyEnhancedSum_le_of_rootBound {n Θ₁ Θ₂ : ℕ+}
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (ct cf: Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A ζ : ℝ)
 (ha: 0 ≤ a) (hζ : 0 ≤ ζ)
 (hr: ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
 (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
 ((ct P: ℝ) * Real.exp (A * P.card / 2) + (cf P: ℝ)) * Real.exp (-ζ * P.card)) ≤ a)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)):
 sosTwoCopyEnhancedSum ρ ct cf A U ≤ Real.exp ((2 * ζ + 4 * a) * U.card)
```

```lean
theorem sosTwoCopyBudget_of_mixedEnvelopes (_hMixed: SosMixedEnvelopesStatement):
 ∃ (c: ℝ) (η ζ a: ℝ → ℝ), 0 < c ∧ Tendsto η atTop (𝓝 0) ∧
 Tendsto ζ atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
 (∀ β, ζ β = 4 * η β + (Real.sqrt (historyBudget β))⁻¹) ∧
 ∀ᶠ β : ℝ in atTop, ∃ N: ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n: ℕ) →
 ∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (U: Finset (PeriodicTile n Θ₁ Θ₂)),
 sosTwoCopyEnhancedSum (fun _ => physicalFootprintReference φ hφ)
 (fun P => (sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P).toNNReal)
 (fun P => (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P).toNNReal)
 (c * β^(2/5:ℝ)) U ≤ Real.exp ((2 * ζ β + 4 * a β) * U.card)
```

* Conditional premise: `_hMixed: SosMixedEnvelopesStatement` is exactly the sole additional hypothesis.
* Absolute c and η,ζ,a precede β and all tori, references, windows; all three rates tend to zero.
* The source damping choice is the displayed equality `ζβ = 4ηβ + (sqrt Bβ)⁻¹`; the enhancement exponent is `Aβ = cβ^(2/5)`.
* The large-temperature and size regime is `∀ᶠ β, ∃ N, ∀ n ≥ N`, uniformly in all periods and references.
* The full coefficient histories are already summed in the actual thin/fat coefficients; their finite real conversion is justified by the proved envelope bounds.
* The definition independently sums both collections inside U. Expanding each `ct * exp(A|P|/2) + cf` distributively is exactly the sum over all thin/fat labels with enhancement exp(Aq/2).
* No union, connectivity or containment restriction beyond each individual collection inside U is imposed, as allowed by the source upper bound.
* The conclusion is exactly `exp((2ζβ + 4aβ)|U|)`; rooted activity smallness is proved internally.
-/
