-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatGeometry
public import TiltedIsing.Impl.Lozenge.GeometryMarkedUnionPresentation

/-! # Actual merged-fat supports have a six-class presentation

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The source representation is derived from a contributing
summand; neither a union presentation nor agreement between presentation
references is a hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A finite nonempty family of marked constituents and a thin
remainder merges into the same geometric family with fixed enlargement
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). The root and connectedness describe the output carrier. -/
theorem markedPhysicalFamilyUnion_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    (n Θ₁ Θ₂ : ℕ+) (K β : ℝ) (hK : 0 ≤ K) (hβ0 : 0 ≤ β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U G : Finset (PeriodicTile n Θ₁ Θ₂)) (P : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (hU : (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hdecomp : U = (Finset.univ.biUnion P) ∪ G)
    (hmem : ∀ j, periodicTilePattern n Θ₁ Θ₂ (P j) ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hsum : (∑ j, ((P j).card : ℝ)) ≤ 2 * U.card)
    (hG : (G.card : ℝ) ≤ historyThinThreshold β * U.card)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ U)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected) :
    periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily (12 * K + 1) β n Θ₁ Θ₂ := by
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hcard (V : Finset (PeriodicTile n Θ₁ Θ₂)) (hV : V ⊆ U) :
      (periodicTilePattern n Θ₁ Θ₂ V).card = V.card :=
    periodicTilePattern_card n Θ₁ Θ₂ _ hφ φ.matching φ.matching_agreement V
      (fun e he => hU (hV he))
  have hPU (o : ι) : P o ⊆ U := by
    intro e he
    rw [hdecomp]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,he⟩)
  let sizes := fun o : ι => (periodicTilePattern n Θ₁ Θ₂ (P o)).card
  choose hrts pp hpp using fun o => (hmem o).2
  have hW : periodicTilePattern n Θ₁ Θ₂ U =
      (Finset.univ.biUnion fun o => (pp o).tiles) ∪ periodicTilePattern n Θ₁ Θ₂ G := by
    simp_rw [hpp]
    rw [hdecomp]
    ext e
    simp only [periodicTilePattern,Finset.mem_image,Finset.mem_union,Finset.mem_biUnion,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨q,(⟨j,hq⟩ | hq),he⟩
      · exact Or.inl ⟨j,q,hq,he⟩
      · exact Or.inr ⟨q,hq,he⟩
    · rintro (⟨j,q,hq,he⟩ | ⟨q,hq,he⟩)
      · exact ⟨q,Or.inl ⟨j,hq⟩,he⟩
      · exact ⟨q,Or.inr hq,he⟩
  have hsub : ∀ e ∈ periodicTilePattern n Θ₁ Θ₂ U, ∃ b ∈ surfacePlaquetteImage φ.spin,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(b.1,b.2) = e := by
    intro e he
    simp only [periodicTilePattern,Finset.mem_image] at he
    obtain ⟨q,hq,rfl⟩ := he
    obtain ⟨b,hb,rfl⟩ := hU hq
    exact ⟨b,hb,(periodicTileEdge_project n Θ₁ Θ₂ b (hφ.1 b hb)).symm⟩
  have hroot' : root ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ U) := by
    simpa only [periodicTilePattern_support] using hroot
  have hmass : (∑ o : ι, (sizes o : ℝ)) ≤ 2 *
      (periodicTilePattern n Θ₁ Θ₂ U).card := by
    simpa only [sizes,hcard _ (Finset.Subset.refl _),hcard _ (hPU _)] using hsum
  have hGU : G ⊆ U := by rw [hdecomp]; exact Finset.subset_union_right
  have hG' : ((periodicTilePattern n Θ₁ Θ₂ G).card : ℝ) ≤ historyThinThreshold β *
      (periodicTilePattern n Θ₁ Θ₂ U).card := by
    simpa only [hcard _ hGU,hcard _ (Finset.Subset.refl _)] using hG
  have hδ : 0 ≤ K * (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg hK
    exact add_nonneg (Real.rpow_nonneg hβ0 _) (by unfold historyLength historyBudget; positivity)
  have hκ : 0 ≤ K * historyRadius β ^ 2 / historyLength β := by
    apply div_nonneg (mul_nonneg hK (sq_nonneg _))
    unfold historyLength
    positivity
  obtain ⟨q,hq⟩ := markedUnion_presentation_of_constituents n Θ₁ Θ₂ (historyRadius β)
    (K * (historyThinThreshold β + historyLength β / historyBudget β))
    (K * historyRadius β ^ 2 / historyLength β) (historyThinThreshold β) 2 hδ hκ
    sizes hrts pp _ hφ φ.matching φ.matching_agreement
    (periodicTilePattern n Θ₁ Θ₂ U) (periodicTilePattern n Θ₁ Θ₂ G) root
    (by ext e; have hh := congrArg (fun T => e ∈ T) hW
        simpa only [Finset.mem_union,Finset.mem_biUnion] using iff_of_eq hh) hsub
    (periodicTilePattern_matching n Θ₁ Θ₂ _ hφ φ.matching φ.matching_agreement U hU)
    (by rw [periodicTilePattern_support]; exact hconn) hroot' hmass hG'
  have hnonempty : Nonempty ι := inferInstance
  obtain ⟨j⟩ := hnonempty
  have hsize := (hmem j).1
  have hsize' : historyBudget β ≤ (periodicTilePattern n Θ₁ Θ₂ U).card :=
    by
      rw [hcard _ (hPU j)] at hsize
      rw [hcard _ (Finset.Subset.refl _)]
      exact hsize.trans (Nat.cast_le.mpr (Finset.card_le_card (hPU j)))
  refine ⟨hsize',root,q.mono ?_ ?_,hq⟩
  · have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0 _
    have hratio : 0 ≤ historyLength β / historyBudget β := by unfold historyLength historyBudget; positivity
    nlinarith [mul_nonneg hK hd,mul_nonneg hK hratio]
  · rw [mul_div_assoc,mul_div_assoc]
    have hz : 0 ≤ historyRadius β ^ 2 / historyLength β := div_nonneg (sq_nonneg _) (by unfold historyLength; positivity)
    nlinarith

/-- Merging preserves the family, with one fixed enlargement of its
budgets, including wrapping supports (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem periodicMarkedFatCoefficient_mem_markedWitnessFamily (K : ℝ) (hK : 0 ≤ K) :
    ∃ K' c : ℝ, 0 ≤ K' ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily K' β n Θ₁ Θ₂ := by
  obtain ⟨C,c,hC,hc,h⟩ := periodicMarkedFatCoefficient_constituents
  let K' := max K C
  let K'' := 12 * K' + 1
  have hK' : 0 ≤ K' := hK.trans (le_max_left _ _)
  refine ⟨K'',c,by dsimp [K'']; positivity,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with β hβ hβ0
  obtain ⟨hR,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ φ ρ root s U hU hconn hsys hfat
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
  exact markedPhysicalFamilyUnion_mem n Θ₁ Θ₂ K' β hK' hβ0 φ U G P hU
    hdecomp hmem hsum hG root (periodicPatternSupport_mono hdata.1 hdata.2.2.1) hconn

end
end TiltedIsing.Impl.RG
end

/-!
## `periodicMarkedFatCoefficient_mem_markedWitnessFamily`

```lean
theorem periodicMarkedFatCoefficient_mem_markedWitnessFamily (K : ℝ) (hK : 0 ≤ K) :
    ∃ K' c : ℝ, 0 ≤ K' ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily K' β n Θ₁ Θ₂
```

* Source thin mass bound: extracted from an actual nonzero fat summand, internally.
* Fixed enlarged six-class budgets: K' is chosen before beta, all periods and references.
* Uniform source regime: eventual beta and radius ≤ c times the torus systole.
* Source output pattern: U, its containing physical reference φ and internal connectedness.
* Source contributing fat support: the nonzero periodicMarkedFatCoefficient hypothesis.
* Six-class geometry: membership in markedWitnessFamily K'; every presentation is constructed.
* No agreement of constituent references or class indices is a premise.
* Wrapping: no lift-injectivity or contractibility restriction occurs.
-/
