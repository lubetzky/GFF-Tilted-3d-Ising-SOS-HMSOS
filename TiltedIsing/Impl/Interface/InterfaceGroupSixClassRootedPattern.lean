-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarked
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionGroupActivities

/-! # Per-pattern bounds for the rooted shifted activity sums

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the `thin` envelope with half the energy reserved and the `fat`
envelope with rooted entropy, once the product of the factors `1 + w_X e^{c₀βm_X/2}` at the anchors of the marks
is bounded).  This file
collects the per-pattern ingredients for the closed rooted budget statement:

* `interfaceGroupPatternSum_le`: for a finite family of genuine groups the sum, over the groups with a
  fixed final pattern `Q` satisfying a selection predicate, of `exp(κ|Q| - t E(g))` is at most
  `exp((κ + C e^{-t/64})|Q|)` (the positive budget, `interfacePerturbedGroupActivity_le`: the index type of
  its `tsum` contains every genuine group at the pattern, so a finite subfamily is dominated);
* `interfaceThinGroupPatternSum_le`: the same for `thin` groups with half the energy reserved
  (`interfacePerturbedThinGroupActivity_le`, energy floor `interfacePerturbedGeometricThinEnergyFloor`);
* injectivity of `Q ↦ periodicTilePattern (faceSetTiles Q)` on patterns of reference faces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open TiltedIsing.Impl.Interface.QuotientBudget
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance rootedPatTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

section Injective

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- `faceSetTiles` is injective on patterns of reference faces. -/
theorem faceSetTiles_injOn {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hQ : (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (h : faceSetTiles φ hφ P = faceSetTiles φ hφ Q) : P = Q := by
  have key : ∀ {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)},
      (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      faceSetTiles φ hφ P = faceSetTiles φ hφ Q → P ⊆ Q := by
    intro P Q hP h q hq
    have hmem : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) ⟨q, hP hq⟩ ∈
        faceSetTiles φ hφ P := mem_faceSetTiles.mpr ⟨⟨q, hP hq⟩, hq, rfl⟩
    rw [h] at hmem
    obtain ⟨s, hs, hss⟩ := mem_faceSetTiles.mp hmem
    have := sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ) hss
    rw [this] at hs
    exact hs
  exact Finset.Subset.antisymm (key hP h) (key hQ h.symm)

/-- `periodicTilePattern` is injective on sets of tiles of a perfect matching. -/
theorem periodicTilePattern_injOn {ψ : Set (HexVertex × HexVertex)}
    (hψ : IsPerfectHoneycombMatching ψ) (Nm : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hN : ∀ e ∈ ψ, Nm.val e.1 = edgeOrientation e.1 e.2)
    {T T' : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hT : (↑T : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (hT' : (↑T' : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (h : periodicTilePattern n Θ₁ Θ₂ T = periodicTilePattern n Θ₁ Θ₂ T') : T = T' := by
  have key : ∀ {T T' : Finset (PeriodicTile n Θ₁ Θ₂)},
      (↑T : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ →
      (↑T' : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ →
      periodicTilePattern n Θ₁ Θ₂ T = periodicTilePattern n Θ₁ Θ₂ T' → T ⊆ T' := by
    intro T T' hT hT' h t ht
    have hmem : periodicTileEdge n Θ₁ Θ₂ t ∈ periodicTilePattern n Θ₁ Θ₂ T :=
      mem_periodicTilePattern_iff.mpr ⟨t, ht, rfl⟩
    rw [h] at hmem
    obtain ⟨t', ht', hte⟩ := mem_periodicTilePattern_iff.mp hmem
    have := periodicTileEdge_injOn_projected n Θ₁ Θ₂ ψ hψ Nm hN (hT' (Finset.mem_coe.mpr ht'))
      (hT (Finset.mem_coe.mpr ht)) hte
    rw [this] at ht'
    exact ht'
  exact Finset.Subset.antisymm (key hT hT' h) (key hT' hT h.symm)

end Injective

section PatternSums

variable {C₀ : ℕ}

/-- A finite family of genuine groups at a fixed pattern with a selection predicate is dominated by the
`tsum` over the geometric groups at that pattern (`InterfacePerturbedGeometricGroupsAtPattern`): if the
`tsum` of the activities is at most `exp Λ`, so is the finite sum of `exp(κ|Q| - t E(g))`. -/
theorem interfacePatternSum_le_of_tsum (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (t κ Λ : ℝ) (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (select : Finset (Finset (InterfaceAtomOf M)) → Prop)
    (L : Finset (Finset (Finset (InterfaceAtomOf M))))
    (hgen : ∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g)
    (hbound : (∑' G : InterfacePerturbedGeometricGroupsAtPattern (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) (interfaceWitnessEnlargement U β M) Q select,
        interfacePerturbedGroupActivity t κ Q G.1) ≤ ENNReal.ofReal (Real.exp Λ)) :
    ∑ g ∈ L.filter (fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g = Q ∧ select g),
        Real.exp (κ * (Q.card : ℝ) - t * interfacePerturbedGroupEnergy g) ≤ Real.exp Λ := by
  set enl := interfaceWitnessEnlargement U β M with henl
  set Lq := L.filter (fun g => mixedFamilyPattern enl g = Q ∧ select g) with hLq
  have hmem : ∀ g : ↥Lq, interfaceGenuineGroup enl g.1 ∧ mixedFamilyPattern enl g.1 = Q ∧ select g.1 :=
    fun g => by
      have := Finset.mem_filter.mp g.2
      exact ⟨hgen g.1 this.1, this.2⟩
  have hX : ∀ g : ↥Lq, ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M), g.1 ∈ interfaceHistoryGroups enl X :=
    fun g => (hmem g).1
  choose X hXg using hX
  let emb : ↥Lq → InterfacePerturbedGeometricGroupsAtPattern (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) enl Q select := fun g =>
    ⟨g.1, ⟨interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
      (interfaceReferenceSurface M)) (X g)
      (interfacePositiveBudget_historyFootprintsInReference (X g)), hXg g⟩,
      (hmem g).2.1, (hmem g).2.2⟩
  have hinj : Function.Injective emb := by
    intro g g' h
    apply Subtype.ext
    exact congrArg (fun x => x.1) h
  have h1 : ∑ g ∈ Lq, interfacePerturbedGroupActivity t κ Q g ≤
      ∑' G : InterfacePerturbedGeometricGroupsAtPattern (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) enl Q select,
        interfacePerturbedGroupActivity t κ Q G.1 := by
    rw [← Finset.tsum_subtype Lq (fun g => interfacePerturbedGroupActivity t κ Q g)]
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun G => interfacePerturbedGroupActivity t κ Q G.1)
  have h2 := h1.trans hbound
  unfold interfacePerturbedGroupActivity at h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at h2
  exact h2

/-- **Positive budget at a fixed pattern, for finite families of genuine groups** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For `t ≥ t₀`, every pattern `Q` of reference faces and every selection predicate, the sum over the groups
of `L` with pattern `Q` satisfying the selection of `exp(κ|Q| - t E(g))` is at most
`exp((κ + C e^{-t/64})|Q|)`. -/
theorem interfaceGroupPatternSum_le :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (κ : ℝ) (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (select : Finset (Finset (InterfaceAtomOf M)) → Prop)
      (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
      (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g) →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      ∑ g ∈ L.filter (fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g = Q ∧ select g),
        Real.exp (κ * (Q.card : ℝ) - t * interfacePerturbedGroupEnergy g) ≤
      Real.exp ((κ + interfacePositiveBudgetRate C t) * (Q.card : ℝ)) := by
  obtain ⟨C, t₀, hC, hb⟩ := interfacePerturbedGroupActivity_le
  refine ⟨C, t₀, hC, fun t ht U β n Θ₁ Θ₂ M κ Q select L hgen hQ => ?_⟩
  exact interfacePatternSum_le_of_tsum U β M t κ _ Q select L hgen
    (hb t ht (interfaceWitnessEnlargement U β M) (interfaceWitnessEnlargement_props U β M).cover κ Q
      select hQ)

/-- **The `thin` envelope at a fixed pattern with half the energy reserved** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): for
the `thin` groups with pattern `Q` (label `interfacePerturbedGeometricGroupIsThin β (2B)`), the sum of
`exp(κ|Q| - t E(g))` is at most `exp((κ - (t/2) d_β/(2B) + C e^{-t/128})|Q|)`, by the energy floor
`d_β |Q|/(2B) ≤ E(g)` of a `thin` group. -/
theorem interfaceThinGroupPatternSum_le :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t ≥ 0, t₀ ≤ t / 2 → ∀ (U : InterfacePerturbation C₀) (β : ℝ)
      (hB : 0 < interfaceHistoryBudget β) {n Θ₁ Θ₂ : ℕ+}
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (κ : ℝ) (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
      (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g) →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      ∑ g ∈ L.filter (fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g = Q ∧
          interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) g),
        Real.exp (κ * (Q.card : ℝ) - t * interfacePerturbedGroupEnergy g) ≤
      Real.exp ((κ - (t / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate C (t / 2)) * (Q.card : ℝ)) := by
  obtain ⟨C, t₀, hC, hb⟩ := interfacePerturbedThinGroupActivity_le
  refine ⟨C, t₀, hC, fun t ht ht₀ U β hB n Θ₁ Θ₂ M κ Q L hgen hQ => ?_⟩
  refine interfacePatternSum_le_of_tsum U β M t κ _ Q _ L hgen ?_
  refine hb t ht ht₀ (interfaceWitnessEnlargement U β M)
    (interfaceWitnessEnlargement_props U β M).cover κ (historyThinThreshold β / (interfaceHistoryBudget β))
    Q _ hQ ?_
  intro G
  obtain ⟨⟨S, hS⟩, hP, hthin⟩ := G.2
  have := interfacePerturbedGeometricThinEnergyFloor β (interfaceHistoryBudget β) (by linarith)
    (interfaceWitnessEnlargement U β M) S.1 G.1 hS hthin
  rw [hP] at this
  exact this

/-- A genuine `fat` group has the tile pattern of its enlarged pattern in `𝒲_n^U`
(genuine wrapper of `interfaceFatGroup_mem_sixClassFamily`). -/
theorem interfaceGenuine_mem_sixClassFamily (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ g : Finset (Finset (InterfaceAtomOf M)),
        interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g →
      ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) ∈
        interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, h⟩ := interfaceFatGroup_mem_sixClassFamily U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ M hs hs2 g hgen hfat => ?_⟩
  obtain ⟨X, hX⟩ := hgen
  have hS : InterfaceAtomsCompatible
      (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
        (interfaceReferenceSurface M)) X (interfacePositiveBudget_historyFootprintsInReference X)).1 :=
    fun a ha b hb hne => (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
        (interfaceReferenceSurface M)) X (interfacePositiveBudget_historyFootprintsInReference X)).2.2
      a ha b hb hne
  exact h β hβ M hs hs2 _ hS g hX hfat

/-- **Rooted entropy of the `fat` group patterns** (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "For `fat` groups the auxiliary sum `eq:interface-perturbed-auxiliary-budget` gives `e^{o_β(1)|P|}` and the same rooted entropy bound applies").  The patterns `Q` of the `fat` genuine groups of a
family through a triangle `x`, of a fixed size `s ≥ B`, are at most `exp(rate_β s)`, with a rate tending to
zero: `Q ↦ periodicTilePattern (faceSetTiles Q)` injects them into the rooted members of `𝒲_n^U`
(`interfaceGenuine_mem_sixClassFamily`, `interfaceSixClassFamily_uniformEntropy`). -/
theorem interfaceFatPatternCount_le (U : InterfacePerturbation C₀) :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₁ : ℝ), 0 < c ∧ c ≤ interfaceCoverc ∧ Tendsto rate atTop (𝓝 0) ∧
      ∀ β : ℝ, β₁ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))),
      (∀ Q ∈ T, ∃ g : Finset (Finset (InterfaceAtomOf M)),
        interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
        ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g ∧
        mixedFamilyPattern (interfaceWitnessEnlargement U β M) g = Q ∧
        x ∈ interfaceFaceFootprint Q) →
      ∀ s : ℕ, interfaceHistoryBudget β ≤ (s : ℝ) →
        ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ Real.exp (rate β * (s : ℝ)) := by
  obtain ⟨β₀, hmem⟩ := interfaceGenuine_mem_sixClassFamily U
  obtain ⟨Ce, ce, hCe, hce, hrate, hev⟩ := interfaceSixClassFamily_uniformEntropy U
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  refine ⟨min ce interfaceCoverc, markedWitnessUniformRate Ce ce (interfaceWitnessConstantOf U),
    max (max β₀ β₂) 1, lt_min hce hc, min_le_right _ _, hrate, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hs hs2 x T hT s hs'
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
  choose! gOf hgOf using hT
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have hE := interfaceWitnessEnlargement_props U β M
  have href : ∀ Q : Finset (InterfaceFaceOf n Θ₁ Θ₂), Q ∈ T →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro Q hQ q hq
    obtain ⟨-, -, hP, -⟩ := hgOf Q hQ
    exact interfaceGroupPattern_mem_reference hE (gOf Q) (by rw [hP]; exact Finset.mem_coe.mp hq)
  have hW : ∀ Q : ↥T', periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q.1) ∈
        markedWitnessFamilyAtBudget (interfaceWitnessConstantOf U) β (interfaceHistoryBudget β) n Θ₁ Θ₂ ∧
      (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) Q.1)).card = s ∧
      x ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂
        (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q.1)) := by
    intro Q
    obtain ⟨hQT, hQs⟩ := Finset.mem_filter.mp Q.2
    obtain ⟨hgen, hfat, hP, hx⟩ := hgOf Q.1 hQT
    have hm := hmem β hβ0 M hscc hs2 (gOf Q.1) hgen hfat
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

/-- **Rooted count of the `thin` group patterns** (§3.2.3 [`sec:sos-positive-expansion`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the patterns `Q`
of `thin` genuine groups through a triangle `x`, of a fixed size `s`, are at most `729^s`
(`Q ↦ periodicTilePattern (faceSetTiles Q)` injects them into the rooted lozenge patterns of the quotient,
`TorusPatterns.rootedPatternCount_bound`). -/
theorem interfaceThinPatternCount_le (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hT : ∀ Q ∈ T, ∃ g : Finset (Finset (InterfaceAtomOf M)),
        interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
        mixedFamilyPattern (interfaceWitnessEnlargement U β M) g = Q ∧
        x ∈ interfaceFaceFootprint Q) (s : ℕ) :
    ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ (729 : ℝ) ^ s := by
  set T' := T.filter (fun Q => Q.card = s) with hT'
  choose! gOf hgOf using hT
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have hE := interfaceWitnessEnlargement_props U β M
  have href : ∀ Q : Finset (InterfaceFaceOf n Θ₁ Θ₂), Q ∈ T →
      (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro Q hQ q hq
    obtain ⟨-, hP, -⟩ := hgOf Q hQ
    exact interfaceGroupPattern_mem_reference hE (gOf Q) (by rw [hP]; exact Finset.mem_coe.mp hq)
  let W : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
    fun Q => periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) Q)
  have hWmem : ∀ Q ∈ T', W Q ∈ TorusPatterns.rootedLozengePatterns x s := by
    intro Q hQ'
    obtain ⟨hQT, hQs⟩ := Finset.mem_filter.mp hQ'
    obtain ⟨⟨X, hX⟩, hP, hx⟩ := hgOf Q hQT
    refine ⟨?_, periodicTilePattern_matching n Θ₁ Θ₂ _ hψ Mh hMh _ (faceSetTiles_subset_tiling _), ?_, ?_⟩
    · exact (periodicTilePattern_card n Θ₁ Θ₂ _ hψ Mh hMh _ (faceSetTiles_subset_tiling _)).trans
        ((faceSetTiles_card (href Q hQT)).trans hQs)
    · show ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles
          (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q)) : Set _)).Connected
      rw [periodicTilePattern_support, periodicPatternSupport_faceSetTiles (href Q hQT)]
      have := interfaceGroup_footprint_connected hE
        (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
          (interfaceReferenceSurface M)) X (interfacePositiveBudget_historyFootprintsInReference X)).1
        (g := gOf Q) hX
      rwa [hP] at this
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

/-- The rooted sum of nonnegative weights of a finite family, bounded by the per-pattern bound `q^{|Q|}`,
the fibre counts `r^s` and the minimal size `k` of a pattern of the family (the proof of Lemma 4.12 [`lem:marked-union-envelopes`], the
product-of-`1+`activity estimate): `∑_g F g ≤ (r q)^k / (1 - r q)`. -/
theorem rootedSum_le_of_patternBounds {Γ Pat : Type*} [DecidableEq Pat] (L : Finset Γ) (pat : Γ → Pat)
    (size : Pat → ℕ) (F : Γ → ℝ) (k : ℕ) (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) (hrq : r * q < 1)
    (hsize : ∀ g ∈ L, k ≤ size (pat g))
    (hweight : ∀ g ∈ L, ∑ g' ∈ L.filter (fun g' => pat g' = pat g), F g' ≤ q ^ size (pat g))
    (hcount : ∀ s : ℕ, (((L.image pat).filter (fun v => size v = s)).card : ℝ) ≤ r ^ s) :
    ∑ g ∈ L, F g ≤ (r * q) ^ k / (1 - r * q) := by
  classical
  have hsum : ∑ g ∈ L, F g = ∑ v ∈ L.image pat, ∑ g ∈ L.filter (fun g => pat g = v), F g :=
    (Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem pat hg) F).symm
  rw [hsum]
  refine markedSize_sum_le_of_fiberBounds (L.image pat) size
    (fun v => ∑ g ∈ L.filter (fun g => pat g = v), F g) k r q hr hq hrq ?_ ?_ ?_
  · intro v hv hne
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact hsize g hg
  · intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact hweight g hg
  · intro s
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcount s)
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩

end PatternSums

end
end TiltedIsing.Impl.Interface
