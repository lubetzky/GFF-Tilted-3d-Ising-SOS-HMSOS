-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedEnvelope
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedPattern

/-! # Rooted counts of the supports of the marked terms

Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`] (which bounds the `thin`
envelope by `e^{-cβ^{2/5}|P|}` and the `fat` envelope by `e^{u_β|P|}`, and counts the `fat`
supports), Remark 4.5 [`rem:rg-sources`] (at most `C₀^m` patterns of size `m` contain a given
triangle, which bounds the rooted counts of the `thin` patterns) and Definition 4.4
[`def:rg-witness`] (the `fat` family is `(ε', R')`-`fat` and has at most `e^{(ε' + C/n)m}` members
of size `m` through `x`).

* `interfaceFacePatternCount_le`: the patterns of reference faces with connected footprint through a
  triangle `x` and of size `s` are at most `729^s` (the `thin` support count; nothing else is used);
* `interfaceMarkedFatPatternCount_le`: the patterns `Q` of the non-`thin` marked terms
  (`InterfaceMarkedTermsAtPattern`) through `x` and of size `s ≥ B` are at most `exp(rate_β s)` with a rate
  tending to zero: by the containment `interfaceMarkedGroup_mem_sixClassFamily` the tile pattern of `Q`
  lies in `𝒲_n^U`, and the rooted count of `𝒲_n^U` is `interfaceSixClassFamily_uniformEntropy`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance markedCountsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

/-- **Rooted count of patterns of reference faces** (§3.2.3 [`sec:sos-positive-expansion`]; the `thin` support count of Definition 4.4 [`def:rg-witness`]):
the patterns `Q` of reference faces of `M` with connected triangle footprint through `x`, of a fixed size
`s`, are at most `729^s` (`Q ↦ periodicTilePattern (faceSetTiles Q)` injects them into the rooted lozenge
patterns of the quotient, `TorusPatterns.rootedPatternCount_bound`). -/
theorem interfaceFacePatternCount_le {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hT : ∀ Q ∈ T, (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint Q : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected ∧
      x ∈ interfaceFaceFootprint Q) (s : ℕ) :
    ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ (729 : ℝ) ^ s := by
  set T' := T.filter (fun Q => Q.card = s) with hT'
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have href : ∀ Q : Finset (InterfaceFaceOf n Θ₁ Θ₂), Q ∈ T →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := fun Q hQ => (hT Q hQ).1
  let W : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
    fun Q => periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q)
  have hWmem : ∀ Q ∈ T', W Q ∈ TorusPatterns.rootedLozengePatterns x s := by
    intro Q hQ'
    obtain ⟨hQT, hQs⟩ := Finset.mem_filter.mp hQ'
    obtain ⟨-, hconn, hx⟩ := hT Q hQT
    refine ⟨?_, periodicTilePattern_matching n Θ₁ Θ₂ _ hψ Mh hMh _ (faceSetTiles_subset_tiling _), ?_, ?_⟩
    · exact (periodicTilePattern_card n Θ₁ Θ₂ _ hψ Mh hMh _ (faceSetTiles_subset_tiling _)).trans
        ((faceSetTiles_card (href Q hQT)).trans hQs)
    · show ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles
          (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q)) : Set _)).Connected
      rw [periodicTilePattern_support, periodicPatternSupport_faceSetTiles (href Q hQT)]
      exact hconn
    · rw [periodicTilePattern_support, periodicPatternSupport_faceSetTiles (href Q hQT)]
      exact hx
  have hWinj : Set.InjOn W (↑T' : Set (Finset (InterfaceFaceOf n Θ₁ Θ₂))) := by
    intro Q hQ Q' hQ' h
    exact faceSetTiles_injOn (href Q (Finset.mem_filter.mp hQ).1) (href Q' (Finset.mem_filter.mp hQ').1)
      (periodicTilePattern_injOn hψ Mh hMh (faceSetTiles_subset_tiling _)
        (faceSetTiles_subset_tiling _) h)
  have hsubset : (↑(T'.image W) : Set _) ⊆ TorusPatterns.rootedLozengePatterns x s := by
    intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hWmem Q hQ
  have hfin : (TorusPatterns.rootedLozengePatterns x s).Finite := Set.toFinite _
  have hcard := (Set.ncard_le_ncard hsubset hfin).trans (TorusPatterns.rootedPatternCount_bound s x)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hWinj] at hcard
  exact_mod_cast hcard

/-- **Rooted entropy of the `fat` marked patterns** (Definition 4.4 [`def:rg-witness`]): the
patterns `Q` of the non-`thin` marked terms of `U` through a triangle `x`, of a fixed size `s ≥ B`, are at
most `exp(rate_β s)`, with a rate tending to zero: `Q ↦ periodicTilePattern (faceSetTiles Q)` injects them
into the rooted members of `𝒲_n^U` (`interfaceMarkedGroup_mem_sixClassFamily`,
`interfaceSixClassFamily_uniformEntropy`). The rate does not depend on the marks. -/
theorem interfaceMarkedFatPatternCount_le {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₁ : ℝ), 0 < c ∧ c ≤ interfaceCoverc ∧ Tendsto rate atTop (𝓝 0) ∧
      ∀ β : ℝ, β₁ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ {Λ : Type} (mfaces : Λ → Finset (InterfaceFaceOf n Θ₁ Θ₂)) (mass : Λ → ℕ) (cm : ℝ),
      0 ≤ cm → (∀ y, (↑(mfaces y) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) →
      (∀ y, ((mfaces y).card : ℝ) ≤ cm * (mass y : ℝ)) →
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))),
      (∀ Q ∈ T, ∃ (A : Finset (InterfaceAtomOf M)) (L : Finset Λ),
        InterfaceAtomsCompatible A ∧
        interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A (L.biUnion mfaces) = Q ∧
        ((honeycombTorus n Θ₁ Θ₂).induce
          (interfaceFaceFootprint Q : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected ∧
        ¬ interfaceMarkedIsThin β (interfaceHistoryBudget β) cm (interfaceWitnessEnlargement U β M)
          mfaces mass A L ∧ x ∈ interfaceFaceFootprint Q) →
      ∀ s : ℕ, interfaceHistoryBudget β ≤ (s : ℝ) →
        ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ Real.exp (rate β * (s : ℝ)) := by
  obtain ⟨β₀, hmem⟩ := interfaceMarkedGroup_mem_sixClassFamily U
  obtain ⟨Ce, ce, hCe, hce, hrate, hev⟩ := interfaceSixClassFamily_uniformEntropy U
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  refine ⟨min ce interfaceCoverc, markedWitnessUniformRate Ce ce (interfaceWitnessConstantOf U),
    max (max β₀ β₂) 1, lt_min hce hc, min_le_right _ _, hrate, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hs hs2 Λ mfaces mass cm hcm hmref hmcard x T hT s hs'
  have hβ0 : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ2' : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ1 : 0 < β := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hβ)
  have hsce : historyRadius β ≤ ce * flatTorusSystole n Θ₁ Θ₂ :=
    hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by
      linarith [flatTorusSystole_ge_third n Θ₁ Θ₂, (by positivity : (0:ℝ) < n)]))
  have hscc : historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ :=
    hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by
      linarith [flatTorusSystole_ge_third n Θ₁ Θ₂, (by positivity : (0:ℝ) < n)]))
  have hsB : 0 < s := by
    have := (interfaceHistoryBudget_pos hβ1).trans_le hs'
    exact_mod_cast this
  obtain ⟨hfin, hcard⟩ := hβ₂ β hβ2' n Θ₁ Θ₂ ⟨s, hsB⟩ x hsce hs'
  set T' := T.filter (fun Q => Q.card = s) with hT'
  choose! AOf LOf hgOf using hT
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have hE := interfaceWitnessEnlargement_props U β M
  have href : ∀ Q : Finset (InterfaceFaceOf n Θ₁ Θ₂), Q ∈ T →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro Q hQ q hq
    obtain ⟨-, hP, -⟩ := hgOf Q hQ
    rw [← hP] at hq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with h | h
    · exact interfaceGroupPattern_mem_reference hE _ h
    · obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp h
      exact hmref y (Finset.mem_coe.mpr hy)
  have hW : ∀ Q : ↥T', periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q.1) ∈
        markedWitnessFamilyAtBudget (interfaceWitnessConstantOf U) β (interfaceHistoryBudget β) n Θ₁ Θ₂ ∧
      (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) Q.1)).card = s ∧
      x ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q.1)) := by
    intro Q
    obtain ⟨hQT, hQs⟩ := Finset.mem_filter.mp Q.2
    obtain ⟨hA, hP, hconn, hfat, hx⟩ := hgOf Q.1 hQT
    have hMkref : (↑((LOf Q.1).biUnion mfaces) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
      intro q hq
      obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
      exact hmref y (Finset.mem_coe.mpr hy)
    have hMkcard : (((LOf Q.1).biUnion mfaces).card : ℝ) ≤ cm * ∑ y ∈ LOf Q.1, (mass y : ℝ) := by
      have h1 : (((LOf Q.1).biUnion mfaces).card : ℝ) ≤ ∑ y ∈ LOf Q.1, ((mfaces y).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h1.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hmcard y
    have hlabel : interfacePerturbedHighCostMass (interfaceHistoryBudget β)
          (interfacePerturbedExpandedComponents (AOf Q.1)) + cm * ∑ y ∈ LOf Q.1, (mass y : ℝ) <
        historyThinThreshold β * (interfaceMarkedPattern (interfaceWitnessEnlargement U β M)
          (AOf Q.1) ((LOf Q.1).biUnion mfaces)).card := by
      unfold interfaceMarkedIsThin at hfat
      exact not_le.mp hfat
    have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint (interfaceMarkedPattern (interfaceWitnessEnlargement U β M)
          (AOf Q.1) ((LOf Q.1).biUnion mfaces)) :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
      rw [hP]; exact hconn
    have hm := hmem β hβ0 M hscc hs2 (AOf Q.1) hA ((LOf Q.1).biUnion mfaces) _ cm hcm hMkref
      hMkcard hconn' hlabel
    rw [hP] at hm
    refine ⟨hm, ?_, ?_⟩
    · exact (periodicTilePattern_card n Θ₁ Θ₂ _ hψ Mh hMh _ (faceSetTiles_subset_tiling _)).trans
        ((faceSetTiles_card (href Q.1 hQT)).trans hQs)
    · rw [periodicTilePattern_support, periodicPatternSupport_faceSetTiles (href Q.1 hQT)]
      exact hx
  let f : ↥T' → rootedInterfaceWitnesses (interfaceWitnessConstantOf U) β n Θ₁ Θ₂ s x := fun Q =>
    ⟨periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q.1), hW Q⟩
  have hf : Function.Injective f := by
    intro Q Q' h
    have h1 := congrArg Subtype.val h
    have h2 := periodicTilePattern_injOn hψ Mh hMh (faceSetTiles_subset_tiling _)
      (faceSetTiles_subset_tiling _) h1
    exact Subtype.ext (faceSetTiles_injOn (href Q.1 (Finset.mem_filter.mp Q.2).1)
      (href Q'.1 (Finset.mem_filter.mp Q'.2).1) h2)
  haveI : Finite (rootedInterfaceWitnesses (interfaceWitnessConstantOf U) β n Θ₁ Θ₂ s x) := hfin
  have hcard' : T'.card ≤ Nat.card (rootedInterfaceWitnesses (interfaceWitnessConstantOf U)
      β n Θ₁ Θ₂ s x) := by
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  exact (Nat.cast_le.mpr hcard').trans hcard

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceFacePatternCount_le`, `interfaceMarkedFatPatternCount_le`

Source: Remark 4.5 [`rem:rg-sources`] (at most `C₀^m` patterns of size `m` contain a given triangle, which bounds the
rooted counts of the `thin` patterns), Definition 4.4 [`def:rg-witness`] (the `fat` family is `(ε', R')`-`fat` and has
at most `e^{(ε' + C/n)m}` members of size `m` through `x`), §4 [`sec:model-grassmann`]
(vanishing rooted entropy of `𝒲_n^U`).
Lean: (a) patterns of reference faces with connected footprint through `x` of size `s`: at most `729^s`
(any `thin` support family; rooted lozenge pattern count); (b) `∃ c rate β₁, 0 < c ≤ interfaceCoverc ∧
rate → 0 ∧ ∀ β ≥ β₁, ∀ M, historyRadius β ≤ c · systole → 2 < systole → ∀ {Λ} mfaces mass cm …, ∀ x T, (∀ Q ∈ T,
∃ A L, compatible ∧ interfaceMarkedPattern = Q ∧ connected ∧ ¬ thin ∧ x ∈ footprint Q) → ∀ s ≥ B,
|{Q ∈ T : |Q| = s}| ≤ exp(rate β · s)`. The rate is that of `interfaceSixClassFamily_uniformEntropy`
(`markedWitnessUniformRate`), independent of the marks. The `C/n` correction of (W) is not needed.
-/
