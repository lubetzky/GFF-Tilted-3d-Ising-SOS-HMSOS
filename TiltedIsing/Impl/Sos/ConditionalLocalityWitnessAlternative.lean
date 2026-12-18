-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityTwoCopyFamily
public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessDiameter
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

/-! # Low thin content forces an SOS reference witness
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. All six-class presentations are extracted from the
actual connected histories. The only family hypotheses are precisely
two disjoint copies, a connected union, and the source thin-mass test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance localityAlternativeVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance localityAlternativeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The fixed witness constant absorbs both complete fat-family budgets
and the thin remainder, including the ceiling in B. -/
theorem sosLocality_twoCopyWitnessBudgets {β : ℝ} (hβ : 1 ≤ β) :
    historyThinThreshold β + 2 * (historyThinThreshold β +
      sosWitnessTorusRadiusConstant * historyLength β / Real.sqrt β) ≤
        sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β) ∧
    6 * 2 * (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β) ≤
      sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β := by
  have hβp : 0 < β := by linarith
  have hBpos := historyBudget_pos hβp
  have hsqrt : 1 ≤ Real.sqrt β := (Real.one_le_sqrt).mpr hβ
  have hBupper : historyBudget β ≤ 2 * Real.sqrt β := by
    have hh := (Nat.ceil_lt_add_one (Real.sqrt_nonneg β)).le
    change (⌈Real.sqrt β⌉₊ : ℝ) ≤ _
    linarith
  have hL : 0 < historyLength β := by unfold historyLength; positivity
  have hLB : historyLength β / Real.sqrt β ≤ 2 * (historyLength β / historyBudget β) := by
    calc
      historyLength β / Real.sqrt β ≤ (2 * historyLength β) / historyBudget β := by
        apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt β) hBpos).mpr
        nlinarith [mul_le_mul_of_nonneg_left hBupper hL.le]
      _ = _ := by ring
  have hC1 : 3 ≤ sosMarkedWitnessConstant := by
    unfold sosMarkedWitnessConstant
    have hh : (1:ℝ) ≤ max sosWitnessTorusRadiusConstant 1 := le_max_right _ _
    linarith
  have hC : 12 * sosWitnessTorusRadiusConstant ≤ sosMarkedWitnessConstant :=
    sosMarkedWitnessConstant_properties.2
  have hδout : historyThinThreshold β + 2 * (historyThinThreshold β +
      sosWitnessTorusRadiusConstant * historyLength β / Real.sqrt β) ≤ sosMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβp.le _
    have hLB0 : 0 ≤ historyLength β / historyBudget β := div_nonneg hL.le hBpos.le
    have hm := mul_le_mul_of_nonneg_left hLB sosWitnessTorusConstantProperties.1.le
    simp only [mul_div_assoc] at hm ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hC1) hd0,
      mul_nonneg (sub_nonneg.mpr hC) hLB0]
  have hκout : 6 * 2 * (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β) ≤ sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β := by
    have h := mul_le_mul_of_nonneg_right hC (div_nonneg (sq_nonneg (historyRadius β))
      hL.le)
    convert h using 1 <;> ring
  exact ⟨hδout,hκout⟩

namespace SosLocalityTwoCopyFamily
variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β}
  {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  (D : SosLocalityTwoCopyFamily B φ hφ)

theorem union_subset_reference : (D.union : Set _) ⊆
    projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  intro q hq
  obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hq
  have hi := (D.mark i).2.2
  have hh : q ∈ sosEnlargedHistoryUnion B (D.mark i).1 := by rw [hi]; exact hqi
  obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hh
  exact sosEnlargedComponentPattern_subset_reference B (D.mark i).1 C hC

/-- Thin tiles and fat component patterns cover the union exactly,
with multiplicities retained only in the thin mass and enhancement. -/
theorem union_eq_fat_union_thin :
    D.union = (Finset.univ.biUnion fun i : D.FatMember => D.pattern i.1) ∪ D.thinTiles := by
  ext q
  simp only [union,thinTiles,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases ht : D.isThin i
    · exact Or.inr ⟨i,ht,hi⟩
    · exact Or.inl ⟨⟨i,ht⟩,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,_,hi⟩)
    · exact ⟨i.1,hi⟩
    · exact ⟨i,hi⟩

/-- The source's low-thin-content alternative, before the diameter step.
The fixed six-class family is the actual fixed-label family, not merely
its orientation-unrestricted entropy envelope. -/
theorem lowThin_mem_witnessFamily (hβ : 1 ≤ β) (hd : historyThinThreshold β < 1)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ D.union : Set _)).Connected)
    (hthin : D.thinMass < historyThinThreshold β * D.union.card) :
    periodicTilePattern n Θ₁ Θ₂ D.union ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ := by
  have hβp : 0 < β := by linarith
  have hne : D.union.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨v⟩ := hconn.nonempty
    have hv := v.property
    simp [he,periodicPatternSupport] at hv
  have hcard : (0:ℝ) < D.union.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hthin' : D.thinMass < D.union.card := by nlinarith
  letI : Nonempty D.FatMember := D.exists_fat_of_thinMass_lt hthin'
  let s := fun i : D.FatMember => (D.pattern i.1).card
  let roots := fun i : D.FatMember =>
    (Classical.choice (sosEnlargedSummand_pattern_connected B (D.mark i.1).1
      (D.pattern i.1) (D.mark i.1).2).nonempty).val
  have hroots (i : D.FatMember) : roots i ∈ periodicPatternSupport n Θ₁ Θ₂ (D.pattern i.1) :=
    (Classical.choice (sosEnlargedSummand_pattern_connected B (D.mark i.1).1
      (D.pattern i.1) (D.mark i.1).2).nonempty).property
  let δ := historyThinThreshold β + sosWitnessTorusRadiusConstant * historyLength β / Real.sqrt β
  let κ := sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β
  have hex (i : D.FatMember) : ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂
      (historyRadius β) δ κ (s i) (roots i),
      p.tiles = periodicTilePattern n Θ₁ Θ₂ (D.pattern i.1) := by
    obtain ⟨p,hp,_⟩ := sosEnlargedFatSummand_sixClasses_fixedLabels B (D.mark i.1).1
      (D.pattern i.1) (D.mark i.1).2 i.2 hsys (roots i) (hroots i)
    exact ⟨p,hp⟩
  let p := fun i : D.FatMember => Classical.choose (hex i)
  have hp (i) : (p i).tiles = periodicTilePattern n Θ₁ Θ₂ (D.pattern i.1) :=
    Classical.choose_spec (hex i)
  let F := physicalFootprintReference φ hφ
  let W := periodicTilePattern n Θ₁ Θ₂ D.union
  let G := periodicTilePattern n Θ₁ Θ₂ D.thinTiles
  have hU := D.union_subset_reference
  have hmatch : TorusPatterns.IsLozengeMatching W :=
    periodicTilePattern_matching n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
      (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2 F.matching F.matching_agreement D.union hU
  have hWcard : W.card = D.union.card :=
    periodicTilePattern_card n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
      (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2 F.matching F.matching_agreement D.union hU
  have hWconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
    change ((honeycombTorus n Θ₁ Θ₂).induce
      (↑(TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ D.union)))).Connected
    rw [periodicTilePattern_support]
    exact hconn
  obtain ⟨root⟩ := hWconn.nonempty
  have hsub : ∀ e ∈ W, ∃ b ∈ surfacePlaquetteImage φ.1,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(b.1,b.2) = e := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,hbt⟩ := hU ht
    refine ⟨b,hb,?_⟩
    rw [← hbt]
    exact (periodicTileEdge_project n Θ₁ Θ₂ b
      ((monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2.1 b hb)).symm
  have hW : W = (Finset.univ.biUnion fun i : D.FatMember => (p i).tiles) ∪ G := by
    dsimp only [W,G]
    rw [D.union_eq_fat_union_thin,periodicTilePattern_union]
    simp_rw [hp]
    exact congrArg (fun T => T ∪ periodicTilePattern n Θ₁ Θ₂ D.thinTiles) Finset.biUnion_image
  have hmass : (∑ i : D.FatMember, (s i : ℝ)) ≤ 2 * W.card := by
    rw [hWcard]
    apply le_trans ?_ D.totalMass_le
    have he := Fintype.sum_subtype_add_sum_subtype (fun i : D.Member => ¬ D.isThin i)
      (fun i : D.Member => ((D.pattern i).card : ℝ))
    have hn : 0 ≤ ∑ i : {i : D.Member // ¬ ¬ D.isThin i}, ((D.pattern i.1).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    change (∑ i : {i : D.Member // ¬ D.isThin i}, ((D.pattern i.1).card : ℝ)) ≤ _
    linarith
  have hG : (G.card : ℝ) ≤ historyThinThreshold β * W.card := by
    rw [hWcard]
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (D.thinTiles_card_le.trans hthin.le)
  have hBsize : historyBudget β ≤ W.card := by
    let i : D.FatMember := Classical.choice inferInstance
    have hh := (sosEnlargedFatSummand_low_and_size B (D.mark i.1).1
      (D.pattern i.1) (D.mark i.1).2 i.2 hd).2
    have hsize : historyBudget β ≤ (D.pattern i.1).card := by
      unfold historyBudget
      exact_mod_cast (Nat.ceil_le.mpr (by linarith : Real.sqrt β ≤ (D.pattern i.1).card))
    exact hsize.trans (by rw [hWcard]; exact_mod_cast Finset.card_le_card (D.pattern_subset_union i.1))
  have hCpos := sosWitnessTorusConstantProperties.1
  have hδ : 0 ≤ δ := by dsimp [δ,historyThinThreshold,historyLength]; positivity
  have hκ : 0 ≤ κ := by dsimp [κ,historyLength]; positivity
  obtain ⟨q,hq,hlabels⟩ := sosLocality_unionPresentation_normalized n Θ₁ Θ₂
    (historyRadius β) δ κ (historyThinThreshold β) 2 hδ hκ s roots p
    (surfacePlaquetteImage φ.1) (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2
    F.matching F.matching_agreement W G root.1 hW hsub hmatch hWconn root.2 hmass hG
  obtain ⟨hδout,hκout⟩ := sosLocality_twoCopyWitnessBudgets hβ
  let q' := (sosLocality_fixedPresentation q).mono hδout hκout
  refine ⟨hBsize,root.1,q',hq,?_⟩
  funext i
  change q.orientations (sosLocality_fixedSlotEquiv i) = (sixTubeClassPair i).2
  rw [hlabels]
  exact sosLocality_fixedSlot_labels i

end SosLocalityTwoCopyFamily

/-- The reference tiling alone, in the source's unordered quotient-edge carrier. -/
def sosPhysicalReferenceEdgeSet {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  {e | ∃ b ∈ surfacePlaquetteImage φ.1,
    Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(b.1,b.2) = e}

/-- `prop:sos-conditional-locality#witness-alternative`, the proof of Proposition 6.18 [`prop:sos-conditional-locality`].
Low thin mass in two actual copies forces the fixed-label reference-only
witness event. The geometric lower bound includes noncontractible unions. -/
theorem sosConditionalLocality_witnessAlternative_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (D : SosLocalityTwoCopyFamily B φ hφ),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ D.union : Set _)).Connected →
      D.thinMass < historyThinThreshold β * D.union.card →
      let W := periodicTilePattern n Θ₁ Θ₂ D.union
      W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ ∧
      historyRadius β * periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) ≤ 256000 * D.union.card ∧
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℝ),
        x ∈ periodicPatternSupport n Θ₁ Θ₂ D.union →
        r/2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W) →
        sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β * r / 512000⌉₊
          (sosPhysicalReferenceEdgeSet φ) := by
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hd.eventually (eventually_lt_nhds zero_lt_one),sosLocality_witnessDiameter,
    sosLocality_referenceEvent_of_witnessDiameter] with β hβ hd hdiam hevent
  obtain ⟨N₁,hN₁⟩ := hdiam
  obtain ⟨N₂,hN₂⟩ := hevent
  refine ⟨max 10 (max N₁ N₂),?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ D hconn hthin W
  have hn10 : (10:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_max_left 10 (max N₁ N₂)).trans hn
  have hsys : 2 < flatTorusSystole n Θ₁ Θ₂ := by
    linarith [flatTorusSystole_ge_third n Θ₁ Θ₂]
  have hW := D.lowThin_mem_witnessFamily hβ hd hsys hconn hthin
  have hU := D.union_subset_reference
  let F := physicalFootprintReference φ hφ
  have hWcard : W.card = D.union.card := periodicTilePattern_card n Θ₁ Θ₂
    (surfacePlaquetteImage φ.1) (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2
    F.matching F.matching_agreement D.union hU
  have hn₁ : N₁ ≤ (n:ℕ) := (le_max_left N₁ N₂).trans ((le_max_right 10 _).trans hn)
  have hn₂ : N₂ ≤ (n:ℕ) := (le_max_right N₁ N₂).trans ((le_max_right 10 _).trans hn)
  refine ⟨hW,by simpa only [hWcard] using hN₁ n Θ₁ Θ₂ hn₁ W hW,?_⟩
  intro x r hx hr
  apply hN₂ n Θ₁ Θ₂ hn₂ W x (sosPhysicalReferenceEdgeSet φ) r hW _ _ hr
  · have hx' : x ∈ TorusPatterns.lozengePatternSupport W := by
      simpa only [W,periodicTilePattern_support] using hx
    simpa only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Sym2.mem_toFinset] using hx'
  · intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,hbt⟩ := hU ht
    refine ⟨b,hb,?_⟩
    rw [← hbt]
    exact (periodicTileEdge_project n Θ₁ Θ₂ b
      ((monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2.1 b hb)).symm

end
end TiltedIsing.Impl.Sos
end

/-!
## Current packet

### `sosConditionalLocality_witnessAlternative_of_mixedEnvelopes`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosConditionalLocality_witnessAlternative_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (D : SosLocalityTwoCopyFamily B φ hφ),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ D.union : Set _)).Connected →
      D.thinMass < historyThinThreshold β * D.union.card →
      let W := periodicTilePattern n Θ₁ Θ₂ D.union
      W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ ∧
      historyRadius β * periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) ≤ 256000 * D.union.card ∧
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℝ),
        x ∈ periodicPatternSupport n Θ₁ Θ₂ D.union →
        r/2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W) →
        sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β * r / 512000⌉₊
          (sosPhysicalReferenceEdgeSet φ)
```

Source-clause mapping:

* Exact additional dependency: `SosMixedEnvelopesStatement`; no presentation or activity budget is assumed.
* Quantifiers: a temperature tail precedes the lower period threshold; the periods, scale record, reference, and actual two-copy family follow it.
* Connected union: the induced honeycomb graph on the actual triangle support is connected; this includes winding unions.
* Low thin content: `D.thinMass < historyThinThreshold β * D.union.card` is the source inequality `q < δ m`.
* Fixed witness family: `W` is the decoded tile union and belongs to the actual fixed-label six-class family.
* Diameter: `historyRadius β * periodicCoveredDiameter ... ≤ 256000 * D.union.card` supplies the absolute area–diameter bound.
* Root and distance: every triangle `x` in the union and every `r` with diameter at least `r/2` force the source reference-only witness event at `ceil(R r / 512000)`.
* Reference-only conclusion: the event is evaluated on `sosPhysicalReferenceEdgeSet φ`, proved to be the original reference edges.
-/
