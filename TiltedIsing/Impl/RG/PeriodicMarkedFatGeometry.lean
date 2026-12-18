-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatSummand
public import TiltedIsing.Impl.Lozenge.GeometryMarkedFatUnion

/-! # Intrinsic fatness of a marked union

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: union the constituent fat cores, add the thin tiles to
the exceptional region, and charge the total constituent mass to 2|U|.
The constituent presentations may use different reference tilings. Their
covered regions, and the final ball-core decomposition, are intrinsic.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance markedFatGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The merged geometric error after the fixed tile/area comparisons
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). It is C/R + C d + C L/B for fixed K. -/
def markedMergedFatnessError (K β : ℝ) : ℝ :=
  64 * (70 / historyRadius β + 32 *
    (K * (historyThinThreshold β + historyLength β / historyBudget β))) +
      32 * historyThinThreshold β

/-- The actual merged-fatness error vanishes at the history scales. -/
theorem markedMergedFatnessError_tendsto (K : ℝ) :
    Tendsto (markedMergedFatnessError K) atTop (𝓝 0) := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi := (tendsto_inv_atTop_zero.comp hR).const_mul (70 : ℝ)
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hLB : Tendsto (fun β => historyLength β / historyBudget β) atTop (𝓝 0) := by
    simpa only [historyLength,historyBudget,witnessLength,witnessBudget,witnessPowerScale,
      Real.sqrt_eq_rpow] using witnessScale_ratios.2.2.2.2.1
  unfold markedMergedFatnessError
  simpa only [div_eq_mul_inv,mul_zero,add_zero,Function.comp_def] using
    (hi.add (((hd.add hLB).const_mul K).const_mul 32)).const_mul 64 |>.add (hd.const_mul 32)

/-- Intrinsic regions commute with finite unions of physical tiles. -/
theorem markedCoveredRegion_biUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicCoveredSupportRegion n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (Finset.univ.biUnion P)) =
      ⋃ j, periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)) := by
  rw [periodicPatternSupport_biUnion n Θ₁ Θ₂ P]
  ext x
  simp only [periodicCoveredSupportRegion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨j,_,huj⟩ := Finset.mem_biUnion.mp hu
    exact ⟨j,u,huj,hx⟩
  · rintro ⟨j,u,hu,hx⟩
    exact ⟨u,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hu⟩,hx⟩

/-- Geometry of a finite union constituents with total mass at
most 2|U| and a thin remainder at most dβ|U|. No common presentation or
ambient-tiling agreement is required of the constituent representations.
The physical containing tiling expresses the source partial-matching carrier. -/
theorem markedFamilyUnion_isFatTorus {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (K β : ℝ) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hR : 2 ≤ historyRadius β) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U G : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hdecomp : U = (Finset.univ.biUnion P) ∪ G)
    (hmem : ∀ j, periodicTilePattern n Θ₁ Θ₂ (P j) ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hs : (∑ j, ((P j).card : ℝ)) ≤ 2 * U.card)
    (hG : (G.card : ℝ) ≤ historyThinThreshold β * U.card) :
    ∃ (hε : 0 < markedMergedFatnessError K β) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨markedMergedFatnessError K β,hε⟩ ⟨historyRadius β / 2,hr⟩ := by
  let δ := K * (historyThinThreshold β + historyLength β / historyBudget β)
  have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ _
  have hδ : 0 ≤ δ := mul_nonneg hK (add_nonneg hd (by
    unfold historyLength historyBudget
    positivity))
  have hRp : 0 < historyRadius β := by linarith
  have he : 0 < 70 / historyRadius β + 32 * δ := by positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  have hε : 0 < markedMergedFatnessError K β := by
    change 0 < 64 * (70 / historyRadius β + 32 * δ) + 32 * historyThinThreshold β
    positivity
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hP (j : ι) : (P j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    intro e he
    apply hU
    rw [hdecomp]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩)
  have hGφ : (G : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    intro e he
    exact hU (hdecomp ▸ Finset.mem_union_right _ he)
  have hfat (j : ι) : IsFatTorus n Θ₁ Θ₂
      (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))
      ⟨70 / historyRadius β + 32 * δ,he⟩ ⟨historyRadius β / 2,hr⟩ := by
    obtain ⟨_,root,p,hp⟩ := hmem j
    have hf := p.isFatTorus hR hδ
    rw [hp] at hf
    unfold IsFatTorusPattern at hf
    rw [periodicTilePattern_coveredRegion n Θ₁ Θ₂ _ hφ φ.matching φ.matching_agreement
      (P j) (hP j)] at hf
    exact hf
  have hsum := periodicCoveredRegion_family_areaSum n Θ₁ Θ₂ _ hφ φ.matching
    φ.matching_agreement U P hU hP 2 (by norm_num) hs
  have hg := periodicCoveredRegion_remainder_area n Θ₁ Θ₂ _ hφ φ.matching
    φ.matching_agreement U G hU hGφ hd hG
  refine ⟨hε,hr,?_⟩
  unfold IsFatTorusPattern
  rw [periodicTilePattern_coveredRegion n Θ₁ Θ₂ _ hφ φ.matching φ.matching_agreement U hU]
  apply isFatTorus_finite_union_of_areaSum n Θ₁ Θ₂
    (fun j => periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ (P j)))
    (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ G)) _
    ⟨70 / historyRadius β + 32 * δ,he⟩ ⟨historyRadius β / 2,hr⟩
    ⟨markedMergedFatnessError K β,hε⟩ 64 (32 * historyThinThreshold β)
    (by norm_num) (mul_nonneg (by norm_num) hd) hfat
  · rw [hdecomp,periodicPatternSupport_union n Θ₁ Θ₂]
    have hh := periodicCoveredSupportRegion_union n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (Finset.univ.biUnion P))
      (periodicPatternSupport n Θ₁ Θ₂ G)
    rw [markedCoveredRegion_biUnion n Θ₁ Θ₂ P] at hh
    convert hh using 1
    congr 1
    ext v
    simp only [Finset.mem_union]
  · simpa only [show (32 : ℝ) * 2 = 64 by norm_num] using hsum
  · exact hg
  · dsimp [markedMergedFatnessError,δ]
    ring_nf
    exact le_rfl

/-- Fatness of the actual nonzero merged-fat coefficient, derived from
its contributing summand rather than assumed as presentation data.
This is the geometric clause of the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; the rooted support
count is a separate remaining clause of the source node. -/
theorem periodicMarkedFatCoefficient_isFatTorus (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
      ∃ (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
          ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩ := by
  obtain ⟨C,c,hC,hc,h⟩ := periodicMarkedFatCoefficient_constituents
  let K' := max K C
  refine ⟨c,markedMergedFatnessError K',hc,markedMergedFatnessError_tendsto K',?_⟩
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with β hβ hβ0
  obtain ⟨hR,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ φ ρ root s U hU hsys hfat
  obtain ⟨j,hj,hm,hW,hF,hs⟩ := hβ n Θ₁ Θ₂ K ρ root s U hsys hfat
  let I := ↥(j.2.1 \ j.2.2)
  let P : Option I → Finset (PeriodicTile n Θ₁ Θ₂) := fun o =>
    o.elim j.1 (fun Q => Q.val)
  let G := j.2.2.biUnion id
  have hdata := periodicMarkedLabel_data (K := K) (β := β) (ρ := ρ)
    (root := root) (s := s) (U := U) (j := j) hj
  have hPunion : Finset.univ.biUnion P = j.1 ∪ (j.2.1 \ j.2.2).biUnion id := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨o,he⟩
      cases o with
      | none => exact Or.inl he
      | some Q => exact Or.inr ⟨Q.val,Q.property,he⟩
    · rintro (he | ⟨Q,hQ,he⟩)
      · exact ⟨none,he⟩
      · exact ⟨some (⟨Q,hQ⟩ : I),he⟩
  have hdecomp : U = (Finset.univ.biUnion P) ∪ G := by
    rw [hPunion,← hdata.2.2.2.2.2.2]
    ext e
    simp only [G,Finset.mem_union,Finset.mem_biUnion,Finset.mem_sdiff,id_eq]
    constructor
    · rintro (he | ⟨Q,hQ,he⟩)
      · exact Or.inl (Or.inl he)
      · by_cases hQT : Q ∈ j.2.2
        · exact Or.inr ⟨Q,hQT,he⟩
        · exact Or.inl (Or.inr ⟨Q,⟨hQ,hQT⟩,he⟩)
    · rintro ((he | ⟨Q,hQ,he⟩) | ⟨Q,hQ,he⟩)
      · exact Or.inl he
      · exact Or.inr ⟨Q,hQ.1,he⟩
      · exact Or.inr ⟨Q,hdata.2.2.2.2.2.1 hQ,he⟩
  have hmem (o : Option I) : periodicTilePattern n Θ₁ Θ₂ (P o) ∈
      markedWitnessFamily K' β n Θ₁ Θ₂ := by
    cases o with
    | none => exact markedWitnessFamily_mono (le_max_left K C) hβ0 hW
    | some Q => exact markedWitnessFamily_mono (le_max_right K C) hβ0 (hF Q.val Q.property)
  have hsum : (∑ o : Option I, ((P o).card : ℝ)) ≤ 2 * U.card := by
    have hh : (∑ o : Option I, ((P o).card : ℝ)) =
        j.1.card + ∑ Q ∈ j.2.1 \ j.2.2, (Q.card : ℝ) := by
      rw [Fintype.sum_option]
      change (j.1.card : ℝ) + (∑ Q : I, (Q.val.card : ℝ)) = _
      congr 1
      exact Finset.sum_coe_sort _ (fun Q : Finset (PeriodicTile n Θ₁ Θ₂) => (Q.card : ℝ))
    rw [hh]
    exact_mod_cast hs
  have hG : (G.card : ℝ) ≤ historyThinThreshold β * U.card := by
    have hgc : G.card ≤ ∑ Q ∈ j.2.2, Q.card := Finset.card_biUnion_le
    have hgc' : (G.card : ℝ) ≤ periodicMarkedLabelMass j := by
      unfold periodicMarkedLabelMass
      exact_mod_cast hgc
    exact hgc'.trans hm.le
  exact markedFamilyUnion_isFatTorus n Θ₁ Θ₂ K' β (hK.trans (le_max_left _ _))
    hβ0 hR φ U G P hU hdecomp hmem hsum hG

end
end TiltedIsing.Impl.RG
end

/-!
## Actual merged-fatness clause (helper)

This is the fatness clause of `lem:marked-union-envelopes#fat-support-count`,
the proof of Lemma 4.12 [`lem:marked-union-envelopes`], not a claim of its still-missing rooted-count clause.

```lean
theorem periodicMarkedFatCoefficient_isFatTorus (K: ℝ) (hK: 0 ≤ K):
 ∃ (c: ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)),
 (U: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
 historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
 ∃ (hε : 0 < ε β) (hr: 0 < historyRadius β / 2),
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U: Set _)
 ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩
```

* Fixed witness constant: `K`, `hK`; the same family used by the actual insertion.
* Uniform geometric constants: `c,ε` precede every volume, reference, root and threshold.
* Vanishing error: `Tendsto ε atTop (𝓝 0)`; the proof uses
 `ε = markedMergedFatnessError (max K C)` for the constituent-family constant C.
* Large beta: `∀ᶠ β in atTop`, with the radius condition `hR` derived.
* Physical partial-matching carrier: U lies in the periodic reference φ.
* Per-pattern coefficient references: arbitrary `ρ`, with no common-reference premise on constituents.
* Source large-volume regime: `historyRadius β ≤ c * flatTorusSystole ...`.
* Actual contributing fat coefficient: `periodicMarkedFatCoefficient ... ≠ 0`.
* Fatness: the conclusion uses the intrinsic covered region of the actual decoded U,
 radius `historyRadius β/2`, and the common vanishing error εβ.
* Positivity needed by the fatness carrier: `hε,hr` are proved outputs.
* Wrapping: no contractibility or small-diameter condition on U or any constituent.
* Geometry is discharged: the proof extracts the finite label allocation, obtains
 each constituent presentation from its coefficient, unions their intrinsic ball
 cores, and pays their area sums with the derived total size ≤ 2|U|.

The source six-class union presentation and uniform rooted support count are not
asserted by this helper. They remain necessary before the full source node or
`lem:marked-union-envelopes` can be claimed.
-/
