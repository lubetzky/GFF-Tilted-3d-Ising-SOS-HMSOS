-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassTiles
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassPeriodic
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinGeometry
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsGroups

/-! # The six-class union geometry of a fat group pattern

The proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`st:interface-completion-geometry`, "A low-cost group has `H ≥ 1` and `|Q| > BH ≥ B`, and its row cover above gives the three classes with the prescribed errors") and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the six-class verification for groups).

For the concrete enlargement `interfaceWitnessEnlargement U β M` and a regrouped group `g` of a compatible
family of base components which is not `thin` (`interfacePerturbedGeometricGroupIsThin` with
`B = 2 ⌈√β⌉`), the tile set `P` of the enlarged pattern of `g` has, for every root, a six-class
presentation with remainder fraction `d_β + C L/B` and exceptional fraction `C R²/L`
(`interfaceFatGroup_presentation`), where `C = interfaceCoverC` is the absolute constant of the cover.
The proof is the exact analogue of the HMSOS `periodicMixedSixClass_of_systole`: the low-cost
components of `g` are replaced by their periodic stack witnesses (`faceSetTiles_enlargement_of_witness`),
the high-cost components are kept as their expanded patterns; the high-cost mass is below `d_β |P|` because
`g` is not `thin`, and the expanded patterns of distinct components of `g` are pairwise disjoint (the
expanded components of a history form an overlap partition), so `Σ |Q_D| ≤ |P|`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance groupSixClassGroupTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance groupSixClassGroupVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- The concrete enlargement has the three properties used by the connecting-union estimate. -/
theorem interfaceWitnessEnlargement_props {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (interfaceWitnessEnlargement U β M) :=
  ⟨fun B => interfaceWitnessEnlargement_cover U β M B,
    fun B => interfaceWitnessEnlargement_subset_reference U β M B,
    fun B hc => interfaceWitnessEnlargement_connected U β M B hc⟩

/-- A non-low-cost expanded component is high cost for the thin label (`B = 2 ⌈√β⌉`). -/
theorem interfaceHighCost_of_not_lowCost {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (D : Finset (InterfaceAtomOf M))
    (h : ¬ InterfaceExpandedComponentLowCost β M D) :
    interfacePerturbedExpandedComponentHighCost (interfaceHistoryBudget β) D := by
  unfold InterfaceExpandedComponentLowCost at h
  push Not at h
  unfold interfacePerturbedExpandedComponentHighCost
  exact h

/-- **The six-class union geometry of a fat group pattern** (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
There is an absolute threshold `β₀` (independent of the perturbation, the torus and the group) such that
for `β ≥ β₀`, every torus with `historyRadius β ≤ c · systole` and `2 < systole`, every physical tiling `M`,
every compatible family `S` of base components and every regrouped group `g` of `S` for the concrete
enlargement which is not `thin`, the tile set `P` of the enlarged pattern of `g` has `interfaceHistoryBudget β ≤ |P|`
and, for each root in its triangle support, a six-class presentation with remainder fraction
`d_β + C L/B` and exceptional fraction `C R²/L` (`C = interfaceCoverC`, `R, L, B` the history scales). -/
theorem interfaceFatGroup_presentation {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ S : Finset (InterfaceAtomOf M), InterfaceAtomsCompatible S →
      ∀ g ∈ interfacePerturbedRegroupedComponents S (interfaceWitnessEnlargement U β M),
      ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g →
      interfaceHistoryBudget β ≤ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
            (historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β)
            (interfaceCoverC * historyRadius β ^ 2 / historyLength β)
            (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
              (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)
            (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) := by
  obtain ⟨β₁, h1⟩ := interface_witnessAt_exists
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  obtain ⟨β₂, h2⟩ := Filter.eventually_atTop.mp (historyScales interfaceCoverC hC)
  refine ⟨max (max β₁ β₂) 2, fun β hβ n Θ₁ Θ₂ M hsys hsys2 S hS g hg hfat => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ3 : 2 ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hβpos, -, -, -, hdth, hR, hL, hB⟩ := h2 β hβ2
  have hφ := sosPhysicalImageReference_monotone M
  set enl := interfaceWitnessEnlargement U β M with henl
  have hE := interfaceWitnessEnlargement_props U β M
  obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
  have hgsub : g ⊆ interfacePerturbedExpandedComponents S := by
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enl _ g).mp hg
    exact mixedComponent_subset enl _ K
  have hcompat : ∀ D ∈ g, InterfaceAtomsCompatible D := fun D hD =>
    interfaceAtomsCompatible_of_mem_expandedComponents hS (hgsub hD)
  have hconnD : ∀ D ∈ g, ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
      ((interfaceExpandedComponentPattern M D : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
        Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected := by
    intro D hD
    have := interfaceExpandedComponentPattern_footprint_connected S (hgsub hD)
    rw [interfaceFaceFootprint_coe] at this
    exact this
  have hexW : ∀ D ∈ g, InterfaceExpandedComponentLowCost β M D → ∃ W, InterfaceWitnessAt U β M D W :=
    fun D hD hlow => h1 U β hβ1 M D (hcompat D hD) (hconnD D hD) hsys hlow
  -- the index family
  let bad : ↥g → Prop := fun D => InterfaceExpandedComponentLowCost β M D.1
  let W : ↥g → Finset (PeriodicTile n Θ₁ Θ₂) := fun D =>
    if h : bad D then Classical.choose (hexW D.1 D.2 h) else ∅
  let T : ↥g → Finset (PeriodicTile n Θ₁ Θ₂) := fun D => familyTiles D.1
  let Ps : ↥g → Finset StackCoverPiece := fun D => familyPieces D.1
  have hWspec : ∀ D, bad D → InterfaceWitnessAt U β M D.1 (W D) := by
    intro D h
    simp only [W, dif_pos h]
    exact Classical.choose_spec (hexW D.1 D.2 h)
  set P := faceSetTiles (interfaceReferenceSurface M) hφ (mixedFamilyPattern enl g) with hPdef
  have href : (↑(mixedFamilyPattern enl g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun q hq => interfaceGroupPattern_mem_reference hE g (Finset.mem_coe.mp hq)
  have hPcard : P.card = (mixedFamilyPattern enl g).card := faceSetTiles_card href
  -- tiles of the pattern are the union of the replaced components
  have hPunion : P = Finset.univ.biUnion (fun D : ↥g => if bad D then W D else T D) := by
    have h1' : P = g.biUnion (fun D => faceSetTiles (interfaceReferenceSurface M) hφ (enl D)) := by
      rw [hPdef]
      unfold TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern
      exact faceSetTiles_biUnion g enl
    rw [h1']
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨D, hD, ht⟩
      refine ⟨D, hD, ?_⟩
      by_cases hb : InterfaceExpandedComponentLowCost β M D
      · have hb' : bad ⟨D, hD⟩ := hb
        rw [if_pos hb']
        rwa [faceSetTiles_enlargement_of_witness M U β D (hWspec ⟨D, hD⟩ hb')] at ht
      · have hb' : ¬ bad ⟨D, hD⟩ := hb
        rw [if_neg hb']
        rwa [faceSetTiles_enlargement_of_not_lowCost M U β D hb] at ht
    · rintro ⟨D, hD, ht⟩
      refine ⟨D, hD, ?_⟩
      by_cases hb : InterfaceExpandedComponentLowCost β M D
      · have hb' : bad ⟨D, hD⟩ := hb
        rw [if_pos hb'] at ht
        rwa [faceSetTiles_enlargement_of_witness M U β D (hWspec ⟨D, hD⟩ hb')]
      · have hb' : ¬ bad ⟨D, hD⟩ := hb
        rw [if_neg hb'] at ht
        rwa [faceSetTiles_enlargement_of_not_lowCost M U β D hb]
  -- connectedness of the support
  have hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
    rw [periodicPatternSupport_faceSetTiles href]
    exact interfaceGroup_footprint_connected hE S hg
  -- good mass
  have hdlt : historyThinThreshold β < 1 := by
    rw [hdth]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hmassF : interfacePerturbedHighCostMass (interfaceHistoryBudget β) g <
      historyThinThreshold β * (mixedFamilyPattern enl g).card := by
    unfold interfacePerturbedGeometricGroupIsThin at hfat
    exact not_le.mp hfat
  have hgood : (∑ j : ↥g, if bad j then (0 : ℝ) else ((T j).card : ℝ)) ≤
      historyThinThreshold β * P.card := by
    rw [hPcard]
    refine le_trans ?_ hmassF.le
    unfold interfacePerturbedHighCostMass
    rw [← Finset.sum_coe_sort g]
    apply Finset.sum_le_sum
    intro D _
    by_cases hb : bad D
    · simp only [hb, if_true]
      split_ifs <;> positivity
    · simp only [hb, if_false]
      rw [if_pos (interfaceHighCost_of_not_lowCost β M D.1 hb)]
      simp only [T, familyTiles_card]
      rfl
  -- mass bound
  have hmass : (∑ j : ↥g, ((T j).card : ℝ)) ≤ 1 * P.card := by
    rw [hPcard, one_mul]
    have hpart := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ :=
      interfaceReferenceSurface M) (hφ := hφ)) S
    have hdisj : (g : Set (Finset (InterfaceAtomOf M))).PairwiseDisjoint
        (fun D => mixedFamilyPattern interfacePerturbedExpandedPattern D) := by
      intro D hD D' hD' hne
      refine (Finset.disjoint_biUnion_left _ _ _).mpr fun a ha => ?_
      refine (Finset.disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
      exact (hpart.2.2 (hgsub hD) (hgsub hD') hne a ha b hb).2
    have hcard := Finset.card_biUnion hdisj
    have hsub : g.biUnion (fun D => mixedFamilyPattern interfacePerturbedExpandedPattern D) ⊆
        mixedFamilyPattern enl g := by
      intro q hq
      obtain ⟨D, hD, hqD⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_biUnion.mpr ⟨D, hD, interfaceWitnessEnlargement_cover U β M D hqD⟩
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    rw [← Finset.sum_coe_sort g] at hle
    have : (∑ j : ↥g, ((T j).card : ℝ)) =
        ((∑ D : ↥g, (mixedFamilyPattern interfacePerturbedExpandedPattern D.1).card : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro D _
      simp only [T, familyTiles_card]
      rfl
    rw [this]
    exact_mod_cast hle
  have hTφ : ∀ j : ↥g, (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage
      (interfaceReferenceSurface M).1 := fun j => familyTiles_subset_tiling j.1
  have hw : ∀ j : ↥g, bad j → PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage (interfaceReferenceSurface M).1) (T j) (W j)
      (fun i : ↥(Ps j) => i.1) := fun j hj => (hWspec j hj).2.1
  have hLpos : 0 < historyLength β := by
    have : 0 < interfaceCoverC * historyRadius β ^ 2 :=
      mul_pos hC (by have : (2:ℝ) ≤ historyRadius β := hR; positivity)
    linarith
  have hBpos : 0 < interfaceHistoryBudget β := by
    have : 0 < interfaceCoverC * historyLength β := mul_pos hC hLpos
    linarith
  have hgen := interfaceGroupSixClass_of_witnesses interfaceCoverC interfaceCoverc (historyRadius β)
    (historyLength β) (interfaceHistoryBudget β) (historyThinThreshold β) 1 hC.le hR hLpos hBpos hsys2
    _ hm Mh hMh T W Ps bad hTφ hw P hPunion hconn hgood hmass
  -- a low-cost component exists, hence the size bound
  have hP0 : 0 < P.card := by
    rw [hPcard]
    obtain ⟨⟨v, hv⟩⟩ := (interfaceGroup_footprint_connected hE S hg).nonempty
    have hv' := Finset.mem_coe.mp hv
    obtain ⟨q, hq, -⟩ := mem_interfaceFaceFootprint.mp hv'
    exact Finset.card_pos.mpr ⟨q, hq⟩
  have hexbad : ∃ D : ↥g, bad D := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ D : ↥g, ¬ bad D := hnone
    have hsum : (P.card : ℝ) ≤ ∑ j : ↥g, if bad j then (0 : ℝ) else ((T j).card : ℝ) := by
      have hP' : P ⊆ Finset.univ.biUnion T := by
        rw [hPunion]
        intro t ht
        obtain ⟨D, -, hD⟩ := Finset.mem_biUnion.mp ht
        rw [if_neg (hall D)] at hD
        exact Finset.mem_biUnion.mpr ⟨D, Finset.mem_univ _, hD⟩
      have := (Finset.card_le_card hP').trans Finset.card_biUnion_le
      have h3 : (P.card : ℝ) ≤ ∑ j : ↥g, ((T j).card : ℝ) := by exact_mod_cast this
      refine h3.trans (le_of_eq (Finset.sum_congr rfl fun D _ => ?_))
      rw [if_neg (hall D)]
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP0
    nlinarith
  obtain ⟨D, hD⟩ := hexbad
  have hsize : interfaceHistoryBudget β ≤ P.card := by
    have hWD := (hWspec D hD).2.2.2
    have hsubW : W D ⊆ P := by
      rw [hPunion]
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨D, Finset.mem_univ _, by rw [if_pos hD]; exact ht⟩
    exact hWD.trans (by exact_mod_cast Finset.card_le_card hsubW)
  refine ⟨hsize, fun root hroot => ?_⟩
  obtain ⟨p, hp⟩ := hgen root hroot
  exact ⟨p.mono (by rw [one_mul]) (by rw [one_mul]), hp⟩

/-- **A fat group pattern is a member of `𝒲_n^U`** (Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]): under the hypotheses of
`interfaceFatGroup_presentation` the lozenge pattern of the enlarged pattern of `g` belongs to
`interfaceSixClassFamily U β n Θ₁ Θ₂` (at the fixed constant `interfaceWitnessConstantOf U`, which dominates
`max(C_cover, 1)`).  Hence the rooted count of fat group patterns of size `s` is at most
`exp(markedWitnessUniformRate · s)` with a vanishing rate (`interfaceSixClassFamily_uniformEntropy`). -/
theorem interfaceFatGroup_mem_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ S : Finset (InterfaceAtomOf M), InterfaceAtomsCompatible S →
      ∀ g ∈ interfacePerturbedRegroupedComponents S (interfaceWitnessEnlargement U β M),
      ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) ∈
        interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₁, h1⟩ := interfaceFatGroup_presentation U
  refine ⟨max β₁ 1, fun β hβ n Θ₁ Θ₂ M hsys hsys2 S hS g hg hfat => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 ≤ β := by linarith [(le_max_right β₁ 1).trans hβ]
  obtain ⟨hsize, hpres⟩ := h1 β hβ1 M hsys hsys2 S hS g hg hfat
  set P := faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
    (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) with hP
  obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
  have hPt := faceSetTiles_subset_tiling (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M)
    (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)
  have hcard := periodicTilePattern_card n Θ₁ Θ₂ _ hm Mh hMh P hPt
  have hPne : P.Nonempty := by
    apply Finset.card_pos.mp
    have : 0 < interfaceHistoryBudget β :=
      interfaceHistoryBudget_pos (by linarith [(le_max_right β₁ 1).trans hβ])
    exact_mod_cast this.trans_le hsize
  obtain ⟨t, ht⟩ := hPne
  have hroot : t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ P :=
    mem_periodicPatternSupport_iff.mpr ⟨t, ht, by simp [periodicTileEdge]⟩
  obtain ⟨p, hp⟩ := hpres t.1 hroot
  have hC := (interfaceCover_spec).1
  have hmem : periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamilyAtBudget (max interfaceCoverC 1) β (interfaceHistoryBudget β) n Θ₁ Θ₂ := by
    refine ⟨?_, t.1, ?_⟩
    · rw [hcard]; exact hsize
    · rw [hcard]
      have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0 _
      have hq : 0 ≤ historyLength β / interfaceHistoryBudget β := by
        unfold historyLength interfaceHistoryBudget historyBudget; positivity
      refine ⟨p.mono ?_ ?_, hp⟩
      · rw [mul_div_assoc]
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_right interfaceCoverC 1)) hd,
          mul_nonneg (sub_nonneg.mpr (le_max_left interfaceCoverC 1)) hq]
      · apply div_le_div_of_nonneg_right _ (by unfold historyLength; positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  refine markedWitnessFamilyAtBudget_mono ?_ hβ0 (interfaceHistoryBudget_nonneg β) hmem
  unfold interfaceWitnessConstantOf
  have h12 : max interfaceCoverC 1 ≤ max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC :=
    max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  have h13 := le_max_left (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
    interfaceAuxiliaryFatWitnessConstant
  linarith [h12, (le_max_right (max sosWitnessTorusRadiusConstant 1) interfaceCoverC).trans' hC.le]

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceFatGroup_presentation`, `interfaceFatGroup_mem_sixClassFamily`

Source: the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`st:interface-completion-geometry`: "For a resulting pattern `P`, sum the absolute weight of each summand into its `thin` envelope if `q ≥ d_β|P|` and into its `fat` envelope otherwise, where `q` is the total footprint size of the high-cost groups. … A low-cost group has `H ≥ 1` and `|Q| > BH ≥ B`, and its row cover above gives the three classes with the prescribed errors"), §4 [`sec:model-grassmann`] (low-cost expanded components are enlarged by the
six-class witness, overlaps regrouped; definition of `𝒲_n^U`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the six-class verification
for groups), with `prop:periodic-witness` (Proposition 3.10 [`prop:periodic-witness`]) for the periodic witnesses.

Lean (both): `∃ β₀, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂} (M: RootingVolumeTorusTiling n Θ₁ Θ₂),
historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ →
∀ S (compatible family of base components), ∀ g ∈ interfacePerturbedRegroupedComponents S
(interfaceWitnessEnlargement U β M), ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
(interfaceWitnessEnlargement U β M) g → ...`, with conclusion (a) `interfaceHistoryBudget β ≤ |P|` and, for every root
in the triangle support of `P`, a `PeriodicSixUnionPresentation` of `P` with remainder fraction
`historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β` and exceptional fraction
`interfaceCoverC * historyRadius β ^ 2 / historyLength β` (`interfaceFatGroup_presentation`), resp. (b)
`periodicTilePattern P ∈ interfaceSixClassFamily U β n Θ₁ Θ₂` (`interfaceFatGroup_mem_sixClassFamily`),
where `P := faceSetTiles (interfaceReferenceSurface M) _ (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)`
is the set of quotient tiles of the enlarged pattern of `g`.

Quantifier order: `U` first (only through the enlargement, whose witness family is `𝒲_n^U`); then the absolute
threshold `β₀` (independent of `U`, the torus, `M`, `S`, `g`: it is the maximum of the threshold of
`interface_witnessAt_exists`, of `historyScales interfaceCoverC`, and `2`); then `β`, the torus, the physical
tiling `M`, the family `S`, the group `g`. Constants: `C = interfaceCoverC` (the absolute constant of the
three-stage cover, `C₀ = 78`), `d_β = β^{-1/10}`, `R, L, B` the history scales; (b) uses the fixed constant
`interfaceWitnessConstantOf U ≥ max(C_cover, 1)`.

Premises and where they are discharged: `S` compatible (holds for the atoms of a complete history; NOT yet
connected to `interfaceGenuineGroup` in these files — the consumer must supply
`interfaceBudgetDecomposeGroups_projectedDisjoint X`, whose statement is the definition of
`InterfaceAtomsCompatible`); the regime `R ≤ c · systole`, `2 < systole` (follows from `n ≥ N(β)` by
`flatTorusSystole_ge_third`); `¬ thin` is the source's "fat" label. Discharged internally: existence of the
witnesses of the low-cost components (`interface_witnessAt_exists`), connectedness of expanded footprints
(`interfaceExpandedComponentPattern_footprint_connected`), pairwise disjointness of the expanded patterns of
the components of `g` (overlap partition), the good-mass bound (`interfaceHighCost_of_not_lowCost`: a component
that is not low cost at `B = ⌈√β⌉` is high cost at `2⌈√β⌉`), the existence of a low-cost component and
`|P| ≥ B`. Remark (not a source error): the `InterfaceExpandedComponentLowCost` uses `B = ⌈√β⌉`, the source
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]ff) `B = 2⌈√β⌉` for the thin label; components in between are enlarged although `thin`-high-cost, which
the proof handles. NOT claimed: the marked union over groups of two copies with marks (`InterfaceMarkedWitnessInput`),
the rooted activity bound, the containment clause.
-/
