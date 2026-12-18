-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassWitness

/-! # The tile-level core of the witness alternative of the connecting-union estimate

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "If `Q<β^{-1/10}m`, the three-class estimate following `eq:sos-two-copy-budget` with `k=C_1M` gives `ℬ_x^U(cRr)`", where `Q=q+C_1M`,
`q` is the total size of the `thin` groups and `M` the sum of mark masses over both copies. In the estimate following `eq:sos-two-copy-budget`:
"At least one group is `fat`, so `m ≥ B`." and "Every tile outside their union belongs to a `thin` group or a mark".

`interfaceMarkedUnion_core` is this argument for abstract groups `Γ` and marks `Λ` carried by tiles of a
perfect honeycomb matching: the groups of two copies `G₁, G₂` (pairwise disjoint tile sets within a copy),
fat groups (not `thin`) with six-class presentations, thin groups, and marks with triangle footprints;
the marked union `Un` is connected, contains `x`, has normalized diameter `≥ ⌈r/16⌉` and cost below
`(d_β/2) |Un|`.  The remainder is the union of the thin groups' tiles and one tile through each triangle
of a mark footprint.  The interface objects are substituted in `InterfaceGroupSixClassMarked`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance groupCoreTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

/-- The sum of a nonnegative function over a union is at most the sum of the two sums. -/
theorem sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

/-- **Core of the witness alternative** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), for abstract groups and marks carried by tiles
of the perfect matching `ψ`.  `Tl g` is the tile set of the group `g`, `gfoot g` its triangle footprint
(`= periodicPatternSupport (Tl g)`), `mfoot y` the triangle footprint of the mark `y`, `mass y` its mass,
`c` the footprint constant (`|mfoot y| ≤ c · mass y`).  `thin` is the `thin` label.  Every group of
`G₁ ∪ G₂` which is not `thin` has size `≥ B` and a six-class presentation at every root with the fat scales;
groups of one copy have disjoint tile sets.  `Un` is the marked union; `hcost` is its cost
`Q = q + c M` below `(d_β/2)|Un|`; `hbad` is the reference-event step `interfaceTileUnion_badEvent`
at the current `(β, n, Θ₁, Θ₂)`. -/
theorem interfaceMarkedUnion_core {C₀ : ℕ} (U : InterfacePerturbation C₀) {β : ℝ} (hβ : 1 ≤ β)
    {n Θ₁ Θ₂ : ℕ+} {ψ : Set (HexVertex × HexVertex)}
    (hψ : IsPerfectHoneycombMatching ψ) (Nm : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hN : ∀ e ∈ ψ, Nm.val e.1 = edgeOrientation e.1 e.2)
    {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ]
    [DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))]
    (Tl : Γ → Finset (PeriodicTile n Θ₁ Θ₂)) (thin : Γ → Prop)
    (gfoot : Γ → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (mfoot : Λ → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (mass : Λ → ℕ) (c : ℝ)
    (hTl : ∀ g, (↑(Tl g) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (hgfoot : ∀ g, gfoot g = periodicPatternSupport n Θ₁ Θ₂ (Tl g))
    (hmfoot : ∀ y, ((mfoot y).card : ℝ) ≤ c * (mass y : ℝ)) (hc : 0 ≤ c)
    (G₁ G₂ : Finset Γ) (M₁ M₂ : Finset Λ)
    (hpres : ∀ g ∈ G₁ ∪ G₂, ¬ thin g → interfaceHistoryBudget β ≤ (Tl g).card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ (Tl g),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
          (historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β)
          (interfaceCoverC * historyRadius β ^ 2 / historyLength β) (Tl g).card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ (Tl g))
    (hdisj₁ : ∀ g ∈ G₁, ∀ g' ∈ G₁, g ≠ g' → Disjoint (Tl g) (Tl g'))
    (hdisj₂ : ∀ g ∈ G₂, ∀ g' ∈ G₂, g ≠ g' → Disjoint (Tl g) (Tl g'))
    (Un : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hUndef : Un = (G₁ ∪ G₂).biUnion gfoot ∪ (M₁ ∪ M₂).biUnion mfoot)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (E : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hE : ∀ t ∈ projectPeriodicTile n Θ₁ Θ₂ '' ψ, periodicTileEdge n Θ₁ Θ₂ t ∈ E) (r : ℝ)
    (hxU : x ∈ Un)
    (hUc : ((honeycombTorus n Θ₁ Θ₂).induce (Un : Set _)).Connected)
    (hdiam : ⌈r / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ Un)
    (hcost : ((∑ g ∈ G₁, if thin g then ((gfoot g).card : ℝ) else 0) +
        ∑ g ∈ G₂, if thin g then ((gfoot g).card : ℝ) else 0) +
          c * ((∑ y ∈ M₁, (mass y : ℝ)) + ∑ y ∈ M₂, (mass y : ℝ)) <
        historyThinThreshold β / 2 * (Un.card : ℝ))
    (hbad : ∀ (Un : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (Wt : Finset (PeriodicTile n Θ₁ Θ₂))
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (E : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) (r : ℝ),
        periodicTilePattern n Θ₁ Θ₂ Wt ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ →
        (↑(periodicTilePattern n Θ₁ Θ₂ Wt) : Set _) ⊆ E →
        x ∈ Un → Un ⊆ periodicPatternSupport n Θ₁ Θ₂ Wt →
        ⌈r / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ Un →
        interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x
          ⌈1 / 1024000 * historyRadius β * r⌉₊ E) :
    interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x
      ⌈1 / 1024000 * historyRadius β * r⌉₊ E := by
  have hβ0 : 0 < β := by linarith
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0.le _
  have hd1 : historyThinThreshold β ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  -- the fat groups of the two copies
  set F₁ : Finset Γ := G₁.filter (fun g => ¬ thin g) with hF₁
  set F₂ : Finset Γ := G₂.filter (fun g => ¬ thin g) with hF₂
  let grp : (↥F₁ ⊕ ↥F₂) → Γ := Sum.elim (fun g => g.1) (fun g => g.1)
  let Tf : (↥F₁ ⊕ ↥F₂) → Finset (PeriodicTile n Θ₁ Θ₂) := fun j => Tl (grp j)
  -- one reference tile through each triangle
  choose tileOf htileOf using exists_tile_of_perfectMatching n Θ₁ Θ₂ hψ
  set Tthin : Finset (PeriodicTile n Θ₁ Θ₂) := ((G₁ ∪ G₂).filter thin).biUnion Tl with hTthin
  set Tmark : Finset (PeriodicTile n Θ₁ Θ₂) :=
    (M₁ ∪ M₂).biUnion (fun y => (mfoot y).image tileOf) with hTmark
  set Gt : Finset (PeriodicTile n Θ₁ Θ₂) := Tthin ∪ Tmark with hGt
  set Wt : Finset (PeriodicTile n Θ₁ Θ₂) := Finset.univ.biUnion Tf ∪ Gt with hWt
  have hWtsub : (↑Wt : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ := by
    intro t ht
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
      exact hTl (grp j) (Finset.mem_coe.mpr hj)
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp h
        exact hTl g (Finset.mem_coe.mpr hg)
      · obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
        exact (htileOf v).1
  have hGtsub : (↑Gt : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ :=
    fun t ht => hWtsub (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp ht)))
  -- every group's tiles lie in `Wt`
  have hgW : ∀ g ∈ G₁ ∪ G₂, Tl g ⊆ Wt := by
    intro g hg t ht
    by_cases hth : thin g
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hth⟩, ht⟩))
    · rcases Finset.mem_union.mp hg with h | h
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨Sum.inl ⟨g, Finset.mem_filter.mpr ⟨h, hth⟩⟩, Finset.mem_univ _, ht⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨Sum.inr ⟨g, Finset.mem_filter.mpr ⟨h, hth⟩⟩, Finset.mem_univ _, ht⟩)
  -- the source of every tile of `Wt`
  have hWt_cases : ∀ t ∈ Wt, (∃ g ∈ G₁ ∪ G₂, t ∈ Tl g) ∨
      (∃ y ∈ M₁ ∪ M₂, ∃ v ∈ mfoot y, tileOf v = t) := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
      left
      refine ⟨grp j, ?_, hj⟩
      rcases j with ⟨g, hg⟩ | ⟨g, hg⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hg).1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hg).1
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨g, hg, hgt⟩ := Finset.mem_biUnion.mp h
        exact Or.inl ⟨g, (Finset.mem_filter.mp hg).1, hgt⟩
      · obtain ⟨y, hy, hty⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hty
        exact Or.inr ⟨y, hy, v, hv, rfl⟩
  have hgUn : ∀ g ∈ G₁ ∪ G₂, gfoot g ⊆ Un := by
    intro g hg v hv
    rw [hUndef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, hv⟩)
  have hmUn : ∀ y ∈ M₁ ∪ M₂, mfoot y ⊆ Un := by
    intro y hy v hv
    rw [hUndef]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hv⟩)
  have hUnSub : Un ⊆ periodicPatternSupport n Θ₁ Θ₂ Wt := by
    intro v hv
    rw [hUndef] at hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.mp h
      rw [hgfoot g] at hvg
      exact periodicPatternSupport_mono n Θ₁ Θ₂ (hgW g hg) hvg
    · obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp h
      have hmem : tileOf v ∈ Wt :=
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨v, hvy, rfl⟩⟩))
      exact mem_periodicPatternSupport_iff.mpr ⟨tileOf v, hmem, (htileOf v).2⟩
  have hmeet : ∀ t ∈ Wt, ∃ v ∈ Un, v ∈ periodicTileEdge n Θ₁ Θ₂ t := by
    intro t ht
    rcases hWt_cases t ht with ⟨g, hg, htg⟩ | ⟨y, hy, v, hv, rfl⟩
    · refine ⟨t.1, hgUn g hg ?_, fst_mem_periodicTileEdge t⟩
      rw [hgfoot g]
      exact fst_mem_periodicPatternSupport htg
    · exact ⟨v, hmUn y hy hv, (htileOf v).2⟩
  have hsuppcard : (periodicPatternSupport n Θ₁ Θ₂ Wt).card = 2 * Wt.card :=
    periodicPatternSupport_card n Θ₁ Θ₂ ψ hψ Nm hN Wt hWtsub
  have hUncard : (Un.card : ℝ) ≤ 2 * (Wt.card : ℝ) := by
    have := Finset.card_le_card hUnSub
    rw [hsuppcard] at this
    exact_mod_cast this
  -- the total size of the fat components
  have hcopy : ∀ (G : Finset Γ), (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint (Tl g) (Tl g')) →
      G ⊆ G₁ ∪ G₂ → ∑ g ∈ G.filter (fun g => ¬ thin g), ((Tl g).card : ℝ) ≤ (Wt.card : ℝ) := by
    intro G hdisj hGsub
    have hd' : ∀ g ∈ G.filter (fun g => ¬ thin g), ∀ g' ∈ G.filter (fun g => ¬ thin g), g ≠ g' →
        Disjoint (Tl g) (Tl g') := fun g hg g' hg' hne =>
      hdisj g (Finset.mem_filter.mp hg).1 g' (Finset.mem_filter.mp hg').1 hne
    have h1 := Finset.card_biUnion hd'
    have h2 : (G.filter (fun g => ¬ thin g)).biUnion Tl ⊆ Wt := by
      intro t ht
      obtain ⟨g, hg, htg⟩ := Finset.mem_biUnion.mp ht
      exact hgW g (hGsub (Finset.mem_filter.mp hg).1) htg
    have h3 := Finset.card_le_card h2
    rw [h1] at h3
    exact_mod_cast h3
  have hs : ∑ j, (((Tf j).card : ℕ) : ℝ) ≤ 2 * (Wt.card : ℝ) := by
    rw [Fintype.sum_sum_type]
    have e1 : ∑ g : ↥F₁, (((Tf (Sum.inl g)).card : ℕ) : ℝ) =
        ∑ g ∈ G₁.filter (fun g => ¬ thin g), ((Tl g).card : ℝ) :=
      Finset.sum_coe_sort F₁ (fun g => ((Tl g).card : ℝ))
    have e2 : ∑ g : ↥F₂, (((Tf (Sum.inr g)).card : ℕ) : ℝ) =
        ∑ g ∈ G₂.filter (fun g => ¬ thin g), ((Tl g).card : ℝ) :=
      Finset.sum_coe_sort F₂ (fun g => ((Tl g).card : ℝ))
    rw [e1, e2]
    have := hcopy G₁ hdisj₁ Finset.subset_union_left
    have := hcopy G₂ hdisj₂ Finset.subset_union_right
    linarith
  -- the remainder is at most the cost
  have hTlfoot : ∀ g, ((Tl g).card : ℝ) ≤ ((gfoot g).card : ℝ) := by
    intro g
    rw [hgfoot g, periodicPatternSupport_card n Θ₁ Θ₂ ψ hψ Nm hN (Tl g) (hTl g)]
    have : (Tl g).card ≤ 2 * (Tl g).card := by omega
    exact_mod_cast this
  have hthinle : (Tthin.card : ℝ) ≤
      (∑ g ∈ G₁, if thin g then ((gfoot g).card : ℝ) else 0) +
        ∑ g ∈ G₂, if thin g then ((gfoot g).card : ℝ) else 0 := by
    have h1 : (Tthin.card : ℝ) ≤ ∑ g ∈ (G₁ ∪ G₂).filter thin, ((Tl g).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ g ∈ (G₁ ∪ G₂).filter thin, ((Tl g).card : ℝ) ≤
        ∑ g ∈ G₁.filter thin, ((Tl g).card : ℝ) + ∑ g ∈ G₂.filter thin, ((Tl g).card : ℝ) := by
      rw [Finset.filter_union]
      exact sum_union_le_add _ _ _ fun _ => Nat.cast_nonneg _
    have h3 : ∀ G : Finset Γ, ∑ g ∈ G.filter thin, ((Tl g).card : ℝ) ≤
        ∑ g ∈ G, if thin g then ((gfoot g).card : ℝ) else 0 := by
      intro G
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun g _ => by
        split_ifs
        · exact hTlfoot g
        · exact le_refl _
    linarith [h3 G₁, h3 G₂]
  have hmarkle : (Tmark.card : ℝ) ≤ c * ((∑ y ∈ M₁, (mass y : ℝ)) + ∑ y ∈ M₂, (mass y : ℝ)) := by
    have h1 : (Tmark.card : ℝ) ≤ ∑ y ∈ M₁ ∪ M₂, (((mfoot y).image tileOf).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ y ∈ M₁ ∪ M₂, (((mfoot y).image tileOf).card : ℝ) ≤
        ∑ y ∈ M₁ ∪ M₂, c * (mass y : ℝ) :=
      Finset.sum_le_sum fun y _ => (Nat.cast_le.mpr Finset.card_image_le).trans (hmfoot y)
    have h3 : ∑ y ∈ M₁ ∪ M₂, c * (mass y : ℝ) ≤
        c * ((∑ y ∈ M₁, (mass y : ℝ)) + ∑ y ∈ M₂, (mass y : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_union_le_add _ _ _ fun _ => Nat.cast_nonneg _) hc
    linarith
  have hGcard : (Gt.card : ℝ) ≤ ((∑ g ∈ G₁, if thin g then ((gfoot g).card : ℝ) else 0) +
        ∑ g ∈ G₂, if thin g then ((gfoot g).card : ℝ) else 0) +
          c * ((∑ y ∈ M₁, (mass y : ℝ)) + ∑ y ∈ M₂, (mass y : ℝ)) := by
    have : (Gt.card : ℝ) ≤ (Tthin.card : ℝ) + (Tmark.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hG : (Gt.card : ℝ) ≤ historyThinThreshold β * (Wt.card : ℝ) := by
    nlinarith [hcost, hGcard, hUncard, hd0]
  -- a fat group exists
  have hι : Nonempty (↥F₁ ⊕ ↥F₂) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hWG : Wt = Gt := by
      simp [hWt]
    have hWc : (Wt.card : ℝ) = (Gt.card : ℝ) := by rw [hWG]
    have hW0 : (0 : ℝ) ≤ (Wt.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hG, hWc, hd1, hW0]
  have hmem := interfaceTileUnion_mem_sixClassFamily U hβ hψ Nm hN Tf Gt
    (fun j => hTl (grp j)) hGtsub
    (fun j => by
      rcases j with ⟨g, hg⟩ | ⟨g, hg⟩
      · exact hpres g (Finset.mem_union_left _ (Finset.mem_filter.mp hg).1)
          (Finset.mem_filter.mp hg).2
      · exact hpres g (Finset.mem_union_right _ (Finset.mem_filter.mp hg).1)
          (Finset.mem_filter.mp hg).2)
    (periodicPatternSupport_connected_of_meets hUc hUnSub hmeet) hs hG hι
  refine hbad Un Wt x E r hmem ?_ hxU hUnSub hdiam
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_periodicTilePattern_iff.mp (Finset.mem_coe.mp he)
  exact hE t (hWtsub (Finset.mem_coe.mpr ht))

end
end TiltedIsing.Impl.Interface
