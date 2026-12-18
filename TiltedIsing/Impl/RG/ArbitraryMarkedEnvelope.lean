-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedNumerics
public import TiltedIsing.Impl.RG.PeriodicMarkedEnvelopeNode

/-! # Absolute merged envelopes beyond the physical coefficient specialization

Lemma 4.12 [`lem:marked-union-envelopes`], the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Arbitrary nonnegative thin/fat
coefficient envelopes with the stated estimates and six-class geometry
have the same uniform merged bounds, including wrapping supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance arbitraryMarkedEnvelopeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryMarkedEnvelopeVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Distinct merged-fat supports, with a containing reference existentially
quantified so that choices of reference never add counting multiplicity. -/
def rootedArbitraryMarkedFatSupports {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s m : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U ∧ U.card = m ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ U ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected ∧
    (∃ φ : PeriodicFootprintReference n Θ₁ Θ₂,
      (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) ∧
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0}

/-- Counting a nonzero merged fat coefficient uses the enlarged six-class
family; all constituent references have already been forgotten. -/
theorem arbitraryMarked_mergedFatCount_of_witnessCount {n Θ₁ Θ₂ : ℕ+}
    (K β E : ℝ) (hK : 0 ≤ K) (hβ : 0 ≤ β) (hR : 2 ≤ historyRadius β)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) (m : ℕ+)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hcf : ∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hcount : historyBudget β ≤ (m:ℝ) →
      (Nat.card (rootedMarkedWitnesses (12*K+1) β n Θ₁ Θ₂ m root):ℝ) ≤ Real.exp (E*(m:ℝ))) :
    Finite (rootedArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
    (Nat.card (rootedArbitraryMarkedFatSupports K β ρ root s m ct cf):ℝ) ≤ Real.exp (E*(m:ℝ)) := by
  have hmem (U : rootedArbitraryMarkedFatSupports K β ρ root s m ct cf) :
      periodicTilePattern n Θ₁ Θ₂ U.val ∈ markedWitnessFamily (12*K+1) β n Θ₁ Θ₂ := by
    obtain ⟨φ,hφ⟩ := U.property.2.2.2.2.1
    exact (arbitraryMarkedFatCoefficient_geometry K β hK hβ hR φ ρ root s U.val ct cf hcf
      hφ U.property.2.2.2.1 U.property.2.2.2.2.2).1
  let f : rootedArbitraryMarkedFatSupports K β ρ root s m ct cf →
      rootedMarkedWitnesses (12*K+1) β n Θ₁ Θ₂ m root := fun U =>
    ⟨periodicTilePattern n Θ₁ Θ₂ U.val,hmem U,
      (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
      by simpa only [periodicTilePattern_support] using U.property.2.2.1⟩
  have hi : Function.Injective f := by
    intro U V h
    exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1
      (congrArg Subtype.val h))
  haveI : Finite (rootedMarkedWitnesses (12*K+1) β n Θ₁ Θ₂ m root) := by
    unfold rootedMarkedWitnesses
    infer_instance
  haveI := Finite.of_injective f hi
  refine ⟨inferInstance,?_⟩
  by_cases hsize : historyBudget β ≤ (m:ℝ)
  · exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi)).trans (hcount hsize)
  · haveI : IsEmpty (rootedArbitraryMarkedFatSupports K β ρ root s m ct cf) := by
      refine ⟨fun U => hsize ?_⟩
      have hh := (hmem U).1
      rw [periodicTilePattern_card_black U.property.1,U.property.2.1] at hh
      exact hh
    simpa using Real.exp_nonneg (E*(m:ℝ))

/-- All numerical, geometric, rooted-count and support-vanishing clauses
for arbitrary envelopes. Intrinsic torus geometry includes wrapping supports. -/
def ArbitraryMarkedEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : Prop :=
  (∀ U, PeriodicBlackAnchored U → ArbitraryMarkedNumericalConclusion K β c ε ρ root s U ct cf) ∧
  (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
    (fun U => arbitraryMarkedThinCoefficient K β ρ root s U ct cf) root m) ≤ 729^m) ∧
  (∀ m : ℕ+, Finite (rootedArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
    (Nat.card (rootedArbitraryMarkedFatSupports K β ρ root s m ct cf):ℝ) ≤ Real.exp (ε*(m:ℝ))) ∧
  (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset (PeriodicTile n Θ₁ Θ₂)),
    (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0 →
    ∃ (he : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _) ⟨ε,he⟩ ⟨historyRadius β/2,hr⟩)

/-- Arbitrary-envelope extension of Lemma 4.12 [`lem:marked-union-envelopes`]. Coefficient and six-class hypotheses are source inputs;
all rooted counts, insertion bounds and merged geometry are conclusions. -/
theorem markedUnionEnvelopes_arbitrary (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (e₀ : ℝ → ℝ) (he₀ : Tendsto e₀ atTop (𝓝 0)) :
    ∃ (η : ℝ) (ε : ℝ → ℝ), 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
      historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
      ArbitraryMarkedInput K β (c*β^(2/5:ℝ)) (e₀ β) ρ ct cf →
      ArbitraryMarkedEnvelopeConclusion K β (c/4) (ε β) ρ root s ct cf := by
  obtain ⟨η₁,e,hη₁,he,hn⟩ := arbitraryMarked_numericalBounds K c hK hc e₀ he₀
  obtain ⟨C,η₂,hC,hη₂,hw⟩ := rootedMarkedWitnesses_uniformEntropy
  have hK' : 0 ≤ 12*K+1 := by positivity
  let w := markedWitnessUniformRate C η₂ (12*K+1)
  let g := markedMergedFatnessError K
  let ε := fun β => |e β| + |w β| + |g β|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using
      (he.abs.add (hw (12*K+1) hK').1.abs).add (markedMergedFatnessError_tendsto K).abs
  have hRlim : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  refine ⟨min η₁ η₂,ε,lt_min hη₁ hη₂,hε,?_⟩
  filter_upwards [hn,(hw (12*K+1) hK').2,hRlim.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (0:ℝ)] with β hn hw hR hβ
  intro n Θ₁ Θ₂ ρ root s ct cf hsys hin
  have hs₁ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_left η₁ η₂) (flatTorusSystole_pos _ _ _).le)
  have hs₂ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_right η₁ η₂) (flatTorusSystole_pos _ _ _).le)
  have heε : e β ≤ ε β := by dsimp [ε]; linarith [le_abs_self (e β),abs_nonneg (w β),abs_nonneg (g β)]
  have hwε : w β ≤ ε β := by dsimp [ε]; linarith [le_abs_self (w β),abs_nonneg (e β),abs_nonneg (g β)]
  have hgε : g β ≤ ε β := by dsimp [ε]; linarith [le_abs_self (g β),abs_nonneg (w β),abs_nonneg (e β)]
  refine ⟨?_,fun m => rootedPeriodicMarkedSupports_count _ root m,?_,?_⟩
  · intro U hU
    obtain ⟨hs,ht0,hf0,ht,hf,hvan⟩ := hn n Θ₁ Θ₂ ρ root s U ct cf hU hs₁ hin
    exact ⟨hs,ht0,hf0,ht,hf.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right heε (Nat.cast_nonneg _))),hvan⟩
  · intro m
    apply arbitraryMarked_mergedFatCount_of_witnessCount K β (ε β) hK hβ hR ρ root s m ct cf hin.fat_geometry
    intro hm
    apply (hw n Θ₁ Θ₂ m root hs₂ hm).2.trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwε (Nat.cast_nonneg _))
  · intro φ U hU hconn hne
    obtain ⟨_,hg,hr,hfat⟩ := arbitraryMarkedFatCoefficient_geometry K β hK hβ hR φ ρ root s U ct cf
      hin.fat_geometry hU hconn hne
    exact ⟨hg.trans_le hgε,hr,markedIsFatTorus_mono hfat hgε⟩

end
end TiltedIsing.Impl.RG
end
