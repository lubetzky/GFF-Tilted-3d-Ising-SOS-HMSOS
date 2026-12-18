-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassGroup

/-! # The six-class union geometry of a MARKED group pattern

Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`] ("Let `H = E + M` be a group's
cost, with `E` its history excess and `M` the sum of its mark masses including multiplicity, and let `Q`
be its footprint ... the carriers of the marks at most `CM` tiles ... For a resulting pattern `P`, sum the absolute weight of each summand into its `thin` envelope if `q≥d_β|P|` and into its `fat` envelope otherwise, where `q` is the total footprint size of the high-cost groups") and §4 [`sec:model-grassmann`]
(`𝒲_n^U`).

A *marked group* is a compatible family `A` of base components together with the reference faces `Mk`
carried by its marks (mark footprints), such that the union of the enlarged patterns of the expanded
components of `A` and `Mk` is overlap-connected.  The marks are high-cost base groups of their own: a mark
of mass `m` has `|Mk| ≤ c m`, and we take `c ≤ B`.  The marked group is `fat` when the total size `q` of its
high-cost base groups, the high-cost expanded components plus the mark carriers (`q = highcost + c M`), is
less than `d_β |P|`.  Then the periodic stack witnesses of the low-cost expanded components together with
the high-cost components and the marks as remainder have a six-class presentation
(`interfaceMarkedGroup_presentation`), the exact analogue of the mark-free
`interfaceFatGroup_presentation`; the marks enter `interfaceGroupSixClass_of_witnesses` as one extra
index which is never low-cost.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance markedGroupTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance markedGroupVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- The pattern of a marked group: the enlarged patterns of the expanded components of the compatible
family `A` together with the reference faces `Mk` carried by the marks (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def interfaceMarkedPattern {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (enl : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (A : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
    (Mk : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  mixedFamilyPattern enl (interfacePerturbedExpandedComponents A) ∪ Mk

/-- **The six-class union geometry of a fat marked group** (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).  There is an
absolute threshold `β₀` such that for `β ≥ β₀`, every torus with `historyRadius β ≤ c · systole` and
`2 < systole`, every physical tiling `M`, every compatible family `A` of base components and every set `Mk`
of reference faces carried by marks of total mass `mass` with `|Mk| ≤ c · mass`, if the marked pattern has
connected footprint and its high-cost size `highcost + c · mass` is below `d_β |P|`, then the tile set of the
marked pattern has `interfaceHistoryBudget β ≤ |P|` and a six-class presentation at every root with remainder
fraction `d_β + 2 C L/B` and exceptional fraction `2 C R²/L`. -/
theorem interfaceMarkedGroup_presentation {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ A : Finset (InterfaceAtomOf M), InterfaceAtomsCompatible A →
      ∀ (Mk : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (mass c : ℝ), 0 ≤ c →
      (↑Mk : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      (Mk.card : ℝ) ≤ c * mass →
      ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk) :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      interfacePerturbedHighCostMass (interfaceHistoryBudget β) (interfacePerturbedExpandedComponents A) +
          c * mass <
        historyThinThreshold β *
          (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk).card →
      interfaceHistoryBudget β ≤ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)).card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
            (historyThinThreshold β + 2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β))
            (2 * (interfaceCoverC * historyRadius β ^ 2 / historyLength β))
            (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
              (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)).card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)
            (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)) := by
  obtain ⟨β₁, h1⟩ := interface_witnessAt_exists
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  obtain ⟨β₂, h2⟩ := Filter.eventually_atTop.mp (historyScales interfaceCoverC hC)
  refine ⟨max (max β₁ β₂) 2, fun β hβ n Θ₁ Θ₂ M hsys hsys2 A hA Mk mass c hc0 hMkref hMkcard
    hconn hlabel => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ3 : 2 ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hβpos, -, -, -, hdth, hR, hL, hB⟩ := h2 β hβ2
  have hφ := sosPhysicalImageReference_monotone M
  set enl := interfaceWitnessEnlargement U β M with henl
  have hE := interfaceWitnessEnlargement_props U β M
  obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
  set Dm := interfacePerturbedExpandedComponents A with hDm
  have hcompat : ∀ D ∈ Dm, InterfaceAtomsCompatible D := fun D hD =>
    interfaceAtomsCompatible_of_mem_expandedComponents hA hD
  have hconnD : ∀ D ∈ Dm, ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
      ((interfaceExpandedComponentPattern M D : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
        Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected := by
    intro D hD
    have := interfaceExpandedComponentPattern_footprint_connected A hD
    rw [interfaceFaceFootprint_coe] at this
    exact this
  have hexW : ∀ D ∈ Dm, InterfaceExpandedComponentLowCost β M D → ∃ W, InterfaceWitnessAt U β M D W :=
    fun D hD hlow => h1 U β hβ1 M D (hcompat D hD) (hconnD D hD) hsys hlow
  -- the index family: the expanded components and one extra index for all the marks
  let bad : (↥Dm ⊕ Unit) → Prop := Sum.elim (fun D => InterfaceExpandedComponentLowCost β M D.1)
    (fun _ => False)
  let W : (↥Dm ⊕ Unit) → Finset (PeriodicTile n Θ₁ Θ₂) := Sum.elim
    (fun D => if h : InterfaceExpandedComponentLowCost β M D.1 then
      Classical.choose (hexW D.1 D.2 h) else ∅) (fun _ => ∅)
  let T : (↥Dm ⊕ Unit) → Finset (PeriodicTile n Θ₁ Θ₂) := Sum.elim
    (fun D => familyTiles D.1) (fun _ => faceSetTiles (interfaceReferenceSurface M) hφ Mk)
  let Ps : (↥Dm ⊕ Unit) → Finset StackCoverPiece := Sum.elim
    (fun D => familyPieces D.1) (fun _ => ∅)
  have hWspec : ∀ D : ↥Dm, InterfaceExpandedComponentLowCost β M D.1 →
      InterfaceWitnessAt U β M D.1 (W (Sum.inl D)) := by
    intro D h
    simp only [W, Sum.elim_inl, dif_pos h]
    exact Classical.choose_spec (hexW D.1 D.2 h)
  set Pt := interfaceMarkedPattern enl A Mk with hPt
  set P := faceSetTiles (interfaceReferenceSurface M) hφ Pt with hPdef
  have hDref : (↑(mixedFamilyPattern enl Dm) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun q hq => interfaceGroupPattern_mem_reference hE Dm (Finset.mem_coe.mp hq)
  have href : (↑Pt : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with h | h
    · exact hDref (Finset.mem_coe.mpr h)
    · exact hMkref (Finset.mem_coe.mpr h)
  have hPcard : P.card = Pt.card := faceSetTiles_card href
  -- tiles of the pattern are the union of the replaced components and the mark tiles
  have hPunion : P = Finset.univ.biUnion (fun j : ↥Dm ⊕ Unit => if bad j then W j else T j) := by
    have h1' : P = Dm.biUnion (fun D => faceSetTiles (interfaceReferenceSurface M) hφ (enl D)) ∪
        faceSetTiles (interfaceReferenceSurface M) hφ Mk := by
      rw [hPdef, hPt]
      unfold interfaceMarkedPattern
      rw [faceSetTiles_union]
      congr 1
      unfold TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern
      exact faceSetTiles_biUnion Dm enl
    rw [h1']
    ext t
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Sum.exists]
    constructor
    · rintro (⟨D, hD, ht⟩ | ht)
      · refine Or.inl ⟨⟨D, hD⟩, ?_⟩
        by_cases hb : InterfaceExpandedComponentLowCost β M D
        · have hb' : bad (Sum.inl ⟨D, hD⟩) := hb
          rw [if_pos hb']
          show t ∈ W (Sum.inl ⟨D, hD⟩)
          rwa [← faceSetTiles_enlargement_of_witness M U β D (hWspec ⟨D, hD⟩ hb)]
        · have hb' : ¬ bad (Sum.inl ⟨D, hD⟩) := hb
          rw [if_neg hb']
          show t ∈ familyTiles D
          rwa [← faceSetTiles_enlargement_of_not_lowCost M U β D hb]
      · exact Or.inr ⟨(), by
          have hb' : ¬ bad (Sum.inr ()) := by simp [bad]
          rw [if_neg hb']; exact ht⟩
    · rintro (⟨⟨D, hD⟩, ht⟩ | ⟨u, ht⟩)
      · refine Or.inl ⟨D, hD, ?_⟩
        by_cases hb : InterfaceExpandedComponentLowCost β M D
        · have hb' : bad (Sum.inl ⟨D, hD⟩) := hb
          rw [if_pos hb'] at ht
          rw [faceSetTiles_enlargement_of_witness M U β D (hWspec ⟨D, hD⟩ hb)]
          exact ht
        · have hb' : ¬ bad (Sum.inl ⟨D, hD⟩) := hb
          rw [if_neg hb'] at ht
          rw [faceSetTiles_enlargement_of_not_lowCost M U β D hb]
          exact ht
      · refine Or.inr ?_
        have hb' : ¬ bad (Sum.inr u) := by simp [bad]
        rw [if_neg hb'] at ht
        exact ht
  -- connectedness of the support
  have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
    rw [periodicPatternSupport_faceSetTiles href]
    exact hconn
  -- the label: the high-cost size of the group is below `d_β |P|`
  have hdlt : historyThinThreshold β < 1 := by
    rw [hdth]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg (by linarith) _
  have hMkT : ((faceSetTiles (interfaceReferenceSurface M) hφ Mk).card : ℝ) ≤ c * mass := by
    rw [faceSetTiles_card hMkref]; exact hMkcard
  have hhigh : (∑ D : ↥Dm, if InterfaceExpandedComponentLowCost β M D.1 then (0 : ℝ)
      else ((familyTiles D.1).card : ℝ)) ≤
      interfacePerturbedHighCostMass (interfaceHistoryBudget β) Dm := by
    unfold interfacePerturbedHighCostMass
    rw [← Finset.sum_coe_sort Dm]
    apply Finset.sum_le_sum
    intro D _
    by_cases hb : InterfaceExpandedComponentLowCost β M D.1
    · simp only [hb, if_true]
      split_ifs <;> positivity
    · simp only [hb, if_false]
      rw [if_pos (interfaceHighCost_of_not_lowCost β M D.1 hb)]
      simp only [familyTiles_card]
      rfl
  have hgood : (∑ j : ↥Dm ⊕ Unit, if bad j then (0 : ℝ) else ((T j).card : ℝ)) ≤
      historyThinThreshold β * P.card := by
    rw [hPcard, Fintype.sum_sum_type]
    have hunit : (∑ _u : Unit, if bad (Sum.inr _u) then (0 : ℝ) else
        ((T (Sum.inr _u)).card : ℝ)) =
        ((faceSetTiles (interfaceReferenceSurface M) hφ Mk).card : ℝ) := by
      simp [bad, T]
    rw [hunit]
    refine le_trans ?_ hlabel.le
    have : (∑ D : ↥Dm, if bad (Sum.inl D) then (0 : ℝ) else ((T (Sum.inl D)).card : ℝ)) =
        ∑ D : ↥Dm, if InterfaceExpandedComponentLowCost β M D.1 then (0 : ℝ)
          else ((familyTiles D.1).card : ℝ) := rfl
    rw [this]
    linarith
  -- mass bound
  have hmassD : (∑ D : ↥Dm, ((familyTiles D.1).card : ℝ)) ≤ (Pt.card : ℝ) := by
    have hpart := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ :=
      interfaceReferenceSurface M) (hφ := hφ)) A
    have hdisj : (Dm : Set (Finset (InterfaceAtomOf M))).PairwiseDisjoint
        (fun D => mixedFamilyPattern interfacePerturbedExpandedPattern D) := by
      intro D hD D' hD' hne
      refine (Finset.disjoint_biUnion_left _ _ _).mpr fun a ha => ?_
      refine (Finset.disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
      exact (hpart.2.2 hD hD' hne a ha b hb).2
    have hcard := Finset.card_biUnion hdisj
    have hsub : Dm.biUnion (fun D => mixedFamilyPattern interfacePerturbedExpandedPattern D) ⊆ Pt := by
      intro q hq
      obtain ⟨D, hD, hqD⟩ := Finset.mem_biUnion.mp hq
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨D, hD, ?_⟩)
      exact interfaceWitnessEnlargement_cover U β M D hqD
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    rw [← Finset.sum_coe_sort Dm] at hle
    have : (∑ j : ↥Dm, ((familyTiles j.1).card : ℝ)) =
        ((∑ D : ↥Dm, (mixedFamilyPattern interfacePerturbedExpandedPattern D.1).card : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro D _
      simp only [familyTiles_card]
      rfl
    rw [this]
    exact_mod_cast hle
  have hP0 : 0 < P.card := by
    rw [hPcard]
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    have hv' := Finset.mem_coe.mp hv
    obtain ⟨q, hq, -⟩ := mem_interfaceFaceFootprint.mp hv'
    exact Finset.card_pos.mpr ⟨q, hq⟩
  have hmass : (∑ j : ↥Dm ⊕ Unit, ((T j).card : ℝ)) ≤ 2 * P.card := by
    rw [Fintype.sum_sum_type]
    have hunit : (∑ _u : Unit, ((T (Sum.inr _u)).card : ℝ)) =
        ((faceSetTiles (interfaceReferenceSurface M) hφ Mk).card : ℝ) := by simp [T]
    rw [hunit]
    have hh : (∑ D : ↥Dm, ((T (Sum.inl D)).card : ℝ)) ≤ (Pt.card : ℝ) := hmassD
    have hlow : c * mass ≤ historyThinThreshold β * (Pt.card : ℝ) := by
      have hnn : 0 ≤ interfacePerturbedHighCostMass (interfaceHistoryBudget β) Dm := by
        unfold interfacePerturbedHighCostMass
        exact Finset.sum_nonneg fun D _ => by split_ifs <;> positivity
      linarith
    have hPtpos : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
    rw [hPcard]
    nlinarith
  have hTφ : ∀ j : ↥Dm ⊕ Unit, (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
      surfacePlaquetteImage (interfaceReferenceSurface M).1 := by
    intro j
    rcases j with D | u
    · exact familyTiles_subset_tiling D.1
    · exact faceSetTiles_subset_tiling _
  have hw : ∀ j : ↥Dm ⊕ Unit, bad j → PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC
      interfaceCoverc (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage (interfaceReferenceSurface M).1) (T j) (W j)
      (fun i : ↥(Ps j) => i.1) := by
    intro j hj
    rcases j with D | u
    · exact (hWspec D hj).2.1
    · exact hj.elim
  have hLpos : 0 < historyLength β := by
    have : 0 < interfaceCoverC * historyRadius β ^ 2 :=
      mul_pos hC (by have : (2:ℝ) ≤ historyRadius β := hR; positivity)
    linarith
  have hBpos : 0 < interfaceHistoryBudget β := by
    have : 0 < interfaceCoverC * historyLength β := mul_pos hC hLpos
    linarith
  have hgen := interfaceGroupSixClass_of_witnesses interfaceCoverC interfaceCoverc (historyRadius β)
    (historyLength β) (interfaceHistoryBudget β) (historyThinThreshold β) 2 hC.le hR hLpos hBpos hsys2
    _ hm Mh hMh T W Ps bad hTφ hw P hPunion hconn' hgood hmass
  -- a low-cost component exists, hence the size bound
  have hexbad : ∃ D : ↥Dm, InterfaceExpandedComponentLowCost β M D.1 := by
    by_contra hnone
    push Not at hnone
    have hsum : (P.card : ℝ) ≤ ∑ j : ↥Dm ⊕ Unit, if bad j then (0 : ℝ) else ((T j).card : ℝ) := by
      have hP' : P ⊆ Finset.univ.biUnion T := by
        rw [hPunion]
        intro t ht
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ht
        have hnb : ¬ bad j := by
          rcases j with D | u
          · exact hnone D
          · simp [bad]
        rw [if_neg hnb] at hj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
      have := (Finset.card_le_card hP').trans Finset.card_biUnion_le
      have h3 : (P.card : ℝ) ≤ ∑ j : ↥Dm ⊕ Unit, ((T j).card : ℝ) := by exact_mod_cast this
      refine h3.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      have hnb : ¬ bad j := by
        rcases j with D | u
        · exact hnone D
        · simp [bad]
      rw [if_neg hnb]
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP0
    nlinarith
  obtain ⟨D, hD⟩ := hexbad
  have hsize : interfaceHistoryBudget β ≤ P.card := by
    have hWD := (hWspec D hD).2.2.2
    have hsubW : W (Sum.inl D) ⊆ P := by
      rw [hPunion]
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨Sum.inl D, Finset.mem_univ _, by
        have hb' : bad (Sum.inl D) := hD
        rw [if_pos hb']; exact ht⟩
    exact hWD.trans (by exact_mod_cast Finset.card_le_card hsubW)
  refine ⟨hsize, fun root hroot => ?_⟩
  obtain ⟨p, hp⟩ := hgen root hroot
  exact ⟨p, hp⟩

/-- **A fat marked group pattern is a member of `𝒲_n^U`** (Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]): under the
hypotheses of `interfaceMarkedGroup_presentation` the lozenge pattern of the tiles of the marked pattern
belongs to `interfaceSixClassFamily U β n Θ₁ Θ₂`, at the same fixed constant
`interfaceWitnessConstantOf U` which contains the mark-free fat groups
(`interfaceFatGroup_mem_sixClassFamily`). -/
theorem interfaceMarkedGroup_mem_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ A : Finset (InterfaceAtomOf M), InterfaceAtomsCompatible A →
      ∀ (Mk : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (mass c : ℝ), 0 ≤ c →
      (↑Mk : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      (Mk.card : ℝ) ≤ c * mass →
      ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk) :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      interfacePerturbedHighCostMass (interfaceHistoryBudget β) (interfacePerturbedExpandedComponents A) +
          c * mass <
        historyThinThreshold β *
          (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk).card →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)) ∈
        interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₁, h1⟩ := interfaceMarkedGroup_presentation U
  refine ⟨max β₁ 1, fun β hβ n Θ₁ Θ₂ M hsys hsys2 A hA Mk mass c hc0 hMkref hMkcard hconn
    hlabel => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 ≤ β := by linarith [(le_max_right β₁ 1).trans hβ]
  obtain ⟨hsize, hpres⟩ := h1 β hβ1 M hsys hsys2 A hA Mk mass c hc0 hMkref hMkcard hconn hlabel
  set P := faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
    (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk) with hP
  obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
  have hPt := faceSetTiles_subset_tiling (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M)
    (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A Mk)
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
  have hmem : periodicTilePattern n Θ₁ Θ₂ P ∈
      markedWitnessFamilyAtBudget (2 * max interfaceCoverC 1) β (interfaceHistoryBudget β) n Θ₁ Θ₂ := by
    refine ⟨?_, t.1, ?_⟩
    · rw [hcard]; exact hsize
    · rw [hcard]
      have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0 _
      have hq : 0 ≤ historyLength β / interfaceHistoryBudget β := by
        unfold historyLength interfaceHistoryBudget historyBudget; positivity
      refine ⟨p.mono ?_ ?_, hp⟩
      · have e : 2 * max interfaceCoverC 1 * (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) =
            2 * max interfaceCoverC 1 * historyThinThreshold β +
              2 * max interfaceCoverC 1 * (historyLength β / interfaceHistoryBudget β) := by ring
        have e2 : 2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β) =
            2 * interfaceCoverC * (historyLength β / interfaceHistoryBudget β) := by ring
        rw [e, e2]
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_right interfaceCoverC 1)) hd,
          mul_nonneg (sub_nonneg.mpr (le_max_left interfaceCoverC 1)) hq]
      · have hL : 0 < historyLength β := by
          unfold historyLength
          have : (0 : ℝ) < β := by linarith [(le_max_right β₁ 1).trans hβ]
          positivity
        have e3 : 2 * (interfaceCoverC * historyRadius β ^ 2 / historyLength β) =
            (2 * interfaceCoverC * historyRadius β ^ 2) / historyLength β := by ring
        rw [e3]
        apply div_le_div_of_nonneg_right _ hL.le
        have := mul_le_mul_of_nonneg_right (le_max_left interfaceCoverC 1) (sq_nonneg (historyRadius β))
        nlinarith
  refine markedWitnessFamilyAtBudget_mono ?_ hβ0 (interfaceHistoryBudget_nonneg β) hmem
  unfold interfaceWitnessConstantOf
  have h12 : max interfaceCoverC 1 ≤ max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC :=
    max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  have h13 : (1 : ℝ) ≤ max interfaceCoverC 1 := le_max_right _ _
  have h14 : (0 : ℝ) < max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC :=
    lt_of_lt_of_le one_pos ((le_max_right sosWitnessTorusRadiusConstant 1).trans (le_max_left _ _))
  have h15 := le_max_left (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
    interfaceAuxiliaryFatWitnessConstant
  linarith [h12, h13, h14]

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceMarkedGroup_presentation`, `interfaceMarkedGroup_mem_sixClassFamily`

Source: Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`] (cost `H = E + M` of a group with
mark masses, the footprint `Q` including the mark carriers, which add at most `CM` tiles, cover by rows and singletons;
a low-cost group, with `|Q| > BH`, gives a three-class witness that enlarges `Q`), §4.1 [`sec:history-image-law`]
(`𝒲_n^U`: the connected patterns with at least `B = 2⌈√β⌉` tiles and a three-class representation), and
Proposition 3.10 [`prop:periodic-witness`]. The Lean statements use a six-class formulation instead:
`interfaceSixClassFamily` admits the patterns with a six-class presentation (`PeriodicSixUnionPresentation`)
at the enlarged constant of `U`, with the remainder and exceptional fractions stated below. This is the
Lean formulation of the family, not the paper's definition of `𝒲_n^U`.

Lean (both): `∃ β₀, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂} (M : RootingVolumeTorusTiling n Θ₁ Θ₂), historyRadius β ≤
interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ → ∀ A (compatible family of base
components), ∀ Mk (reference faces carried by marks) mass c, 0 ≤ c → Mk ⊆ reference → |Mk| ≤ c * mass → (the
footprint of `interfaceMarkedPattern enl A Mk` is connected) → highcost(A) + c * mass < d_β * |P| → …`, with
conclusion (presentation) `interfaceHistoryBudget β ≤ |P|` and a six-class presentation at every root of `P` with
remainder fraction `d_β + 2 C L/B` and exceptional fraction `2 C R²/L`, resp. (membership) `periodicTilePattern P ∈
interfaceSixClassFamily U β n Θ₁ Θ₂`, where `P` is the tile set of the marked pattern (enlarged expanded
components of `A` together with `Mk`).

Quantifier order and constants: `U` first (only through the enlargement); then the absolute threshold `β₀`
(independent of `U`, the torus, `M`, `A`, `Mk`, `c`); then `β`, the torus, `M`, `A`, `Mk`, `mass`, `c`.
`C = interfaceCoverC` (the absolute cover constant, `C₀ = 78`); the marks enter only through `|Mk| ≤ c * mass`
and the label, so NO constant depends on `c` or on the mark family; membership is at the single constant
`interfaceWitnessConstantOf U ≥ 2 max(C, 1)`.

Premises and where they are discharged: `A` compatible (holds for the atoms of a complete history,
`interfaceBudgetDecomposeGroups_projectedDisjoint`); connected footprint and the label are the hypotheses
that define a fat marked term (`InterfaceMarkedTermsAtPattern`, `interfaceMarkedIsThin`); the regime
`R ≤ c · systole`, `2 < systole` follows from `n ≥ N(β)`. Discharged internally: existence of the witnesses of
the low-cost components (`interface_witnessAt_exists`), disjointness of the expanded patterns of the
components, the good mass `Σ_{high-cost} |Q_D| + |Mk| ≤ d |P|`, the mass `Σ |T_j| ≤ (1 + d) |P| ≤ 2 |P|`,
existence of a low-cost component and `|P| ≥ B`. The marks are one extra index of
`interfaceGroupSixClass_of_witnesses` which is never low-cost. NOT claimed: any bound on a weight.
-/
