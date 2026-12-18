-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassCover
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassDiameter
public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily
public import TiltedIsing.Impl.Lozenge.GeometryMarkedUnionPresentation

/-! # The six-class verification for a union of fat group patterns with a remainder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("If `Q<β^{-1/10}m`, the three-class estimate following `eq:sos-two-copy-budget` with `k=C_1M` gives `ℬ_x^U(cRr)`"; there "At least one group is `fat`, so `m ≥ B`", and
"Thus a union from `x` to distance `r` forces a witness through `x` of size at least `cRr`").

This file proves the two tile-level halves of that step, with no interface objects:

* `interfaceTileUnion_mem_sixClassFamily`: a set `Wt` of reference tiles which is the union of the
  tile sets `Tf j` of finitely many fat components (each with a six-class presentation at the fat
  scales, `a = 2` copies) and a remainder `Gt` of at most `d_β |Wt|` tiles, with connected support, is
  a member of `𝒲_n^U`, by `markedUnion_presentation_of_constituents` (the HMSOS union step,
  the proof of Lemma 4.12 [`lem:marked-union-envelopes`]);
* `interfaceTileUnion_badEvent`: a member of `𝒲_n^U` whose support contains a connected triangle set
  `Un` of normalized diameter `≥ ⌈r/16⌉` through `x`, contained in the reference tiles, forces the
  witness event at `⌈R_β r/1024000⌉` (the SOS template `sosLocality_lowCostReferenceEvent_of_mixedEnvelopes`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance groupWitnessTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance groupWitnessVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

theorem interfaceWitnessConstantOf_ge_twelve {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    12 ≤ interfaceWitnessConstantOf U ∧ 12 * interfaceCoverC ≤ interfaceWitnessConstantOf U := by
  unfold interfaceWitnessConstantOf
  have h1 : (1 : ℝ) ≤ max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h2 : interfaceCoverC ≤ max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC :=
    le_max_right _ _
  have h3 := le_max_left (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
    interfaceAuxiliaryFatWitnessConstant
  constructor <;> linarith

/-- **The union of fat components and a thin remainder is a member of `𝒲_n^U`** (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  `Tf j` are the tile sets of the fat components, each with a six-class presentation
for every root at the fat scales `(d_β + C L/B, C R²/L)` and size at least `B`; `Gt` is the remainder
(thin tiles and tiles meeting marks); the total mass of the components is at most twice the size of the
union, the remainder at most `d_β` times it, the support is connected, and some component exists. -/
theorem interfaceTileUnion_mem_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {β : ℝ} (hβ : 1 ≤ β) {n Θ₁ Θ₂ : ℕ+} {ψ : Set (HexVertex × HexVertex)}
    (hψ : IsPerfectHoneycombMatching ψ) (Nm : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hN : ∀ e ∈ ψ, Nm.val e.1 = edgeOrientation e.1 e.2)
    {ι : Type} [Fintype ι] (Tf : ι → Finset (PeriodicTile n Θ₁ Θ₂))
    (Gt : Finset (PeriodicTile n Θ₁ Θ₂))
    (hTf : ∀ j, (↑(Tf j) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (hGt : (↑Gt : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (hpres : ∀ j, interfaceHistoryBudget β ≤ (Tf j).card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ (Tf j),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
          (historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β)
          (interfaceCoverC * historyRadius β ^ 2 / historyLength β) (Tf j).card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ (Tf j))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (Finset.univ.biUnion Tf ∪ Gt) : Set _)).Connected)
    (hs : ∑ j, ((Tf j).card : ℝ) ≤ 2 * ((Finset.univ.biUnion Tf ∪ Gt).card : ℝ))
    (hG : (Gt.card : ℝ) ≤ historyThinThreshold β * ((Finset.univ.biUnion Tf ∪ Gt).card : ℝ))
    (hι : Nonempty ι) :
    periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion Tf ∪ Gt) ∈
      interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  have hβ0 : 0 < β := by linarith
  set Wt : Finset (PeriodicTile n Θ₁ Θ₂) := Finset.univ.biUnion Tf ∪ Gt with hWt
  have hWtsub : (↑Wt : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ := by
    intro t ht
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
      exact hTf j (Finset.mem_coe.mpr hj)
    · exact hGt (Finset.mem_coe.mpr h)
  set W := periodicTilePattern n Θ₁ Θ₂ Wt with hWdef
  have hmatch : TorusPatterns.IsLozengeMatching W :=
    periodicTilePattern_matching n Θ₁ Θ₂ ψ hψ Nm hN Wt hWtsub
  have hWcard : W.card = Wt.card := periodicTilePattern_card n Θ₁ Θ₂ ψ hψ Nm hN Wt hWtsub
  have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce
      (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
    rw [hWdef, periodicTilePattern_support]
    exact hconn
  obtain ⟨root⟩ := hconn'.nonempty
  have hsub : ∀ e ∈ W, ∃ b ∈ ψ,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(b.1, b.2) = e := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, hbt⟩ := hWtsub (Finset.mem_coe.mpr ht)
    refine ⟨b, hb, ?_⟩
    rw [← hbt]
    exact (periodicTileEdge_project n Θ₁ Θ₂ b (hψ.1 b hb)).symm
  have hroots : ∀ j, ∃ r, r ∈ periodicPatternSupport n Θ₁ Θ₂ (Tf j) := by
    intro j
    have hB := interfaceHistoryBudget_pos hβ0
    have hne : (Tf j).Nonempty := by
      apply Finset.card_pos.mp
      have := (hpres j).1
      exact_mod_cast hB.trans_le this
    obtain ⟨t, ht⟩ := hne
    exact ⟨t.1, fst_mem_periodicPatternSupport ht⟩
  choose roots hroot using hroots
  choose p hp using fun j => (hpres j).2 (roots j) (hroot j)
  have hδ : 0 ≤ historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β := by
    have hC := interfaceCover_spec.1
    have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0.le _
    have hq : 0 ≤ interfaceCoverC * historyLength β / interfaceHistoryBudget β := by
      unfold historyLength interfaceHistoryBudget historyBudget; positivity
    linarith
  have hκ : 0 ≤ interfaceCoverC * historyRadius β ^ 2 / historyLength β := by
    have hC := interfaceCover_spec.1
    unfold historyLength historyRadius; positivity
  obtain ⟨q, hq⟩ := markedUnion_presentation_of_constituents n Θ₁ Θ₂ (historyRadius β)
    (historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β)
    (interfaceCoverC * historyRadius β ^ 2 / historyLength β) (historyThinThreshold β) 2 hδ hκ
    (fun j => (Tf j).card) roots p ψ hψ Nm hN W (periodicTilePattern n Θ₁ Θ₂ Gt) root.1
    (by
      rw [hWdef, hWt, periodicTilePattern_union]
      congr 1
      have : (Finset.univ.biUnion fun j => (p j).tiles) =
          Finset.univ.biUnion fun j => periodicTilePattern n Θ₁ Θ₂ (Tf j) := by
        congr 1; funext j; exact hp j
      rw [this]
      exact (Finset.biUnion_image (s := Finset.univ) (t := Tf)
        (f := periodicTileEdge n Θ₁ Θ₂)))
    hsub hmatch hconn' root.2 (by rw [hWcard]; exact hs)
    ((Nat.cast_le.mpr Finset.card_image_le).trans (by rw [hWcard]; exact hG))
  obtain ⟨j₀⟩ := hι
  have hBW : interfaceHistoryBudget β ≤ W.card := by
    rw [hWcard]
    have h1 := (hpres j₀).1
    have h2 : (Tf j₀).card ≤ Wt.card :=
      Finset.card_le_card (fun t ht => Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, ht⟩))
    exact h1.trans (by exact_mod_cast h2)
  obtain ⟨hK12, hKC⟩ := interfaceWitnessConstantOf_ge_twelve U
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ0.le _
  have hL0 : 0 ≤ historyLength β / interfaceHistoryBudget β := by
    unfold historyLength interfaceHistoryBudget historyBudget; positivity
  have hR0 : 0 ≤ historyRadius β ^ 2 / historyLength β := by
    unfold historyLength historyRadius; positivity
  have hC0 := interfaceCover_spec.1
  refine ⟨hBW, root.1, q.mono ?_ ?_, hq⟩
  · rw [mul_div_assoc]
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : (3 : ℝ) ≤ interfaceWitnessConstantOf U)) hd0,
      mul_nonneg (sub_nonneg.mpr (by linarith : 2 * interfaceCoverC ≤ interfaceWitnessConstantOf U)) hL0]
  · rw [mul_div_assoc, mul_div_assoc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hKC) hR0]

/-- **The reference event for a connected triangle union inside a member of `𝒲_n^U`**
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], via the SOS template `sosLocality_lowCostReferenceEvent_of_mixedEnvelopes`).  If the
tile pattern of `Wt` is a member of `𝒲_n^U`, contained in the edge set `E`, whose support contains a
connected triangle set `Un` through `x` of normalized connection diameter at least `⌈r/16⌉`, then the
witness event `ℬ_x^U(⌈R_β r/1024000⌉)` of `𝒲_n^U` on `E` holds.  The radius is
`⌈(1/1024000) R_β r⌉`, as in `interfaceQuenchedBadEvent` with `c_w = 1/1024000`. -/
theorem interfaceTileUnion_badEvent {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ∀ (Un : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (Wt : Finset (PeriodicTile n Θ₁ Θ₂))
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (E : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) (r : ℝ),
        periodicTilePattern n Θ₁ Θ₂ Wt ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ →
        (↑(periodicTilePattern n Θ₁ Θ₂ Wt) : Set _) ⊆ E →
        x ∈ Un → Un ⊆ periodicPatternSupport n Θ₁ Θ₂ Wt →
        ⌈r / 16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ Un →
        interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x
          ⌈1 / 1024000 * historyRadius β * r⌉₊ E := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), interfaceSixClassFamily_referenceEvent U] with β hβ hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n Θ₁ Θ₂ hn Un Wt x E r hW hWE hx hUn hd => ?_⟩
  obtain ⟨hB, -, hconn⟩ := interfaceSixClassFamily_properties hW
  set W := periodicTilePattern n Θ₁ Θ₂ Wt with hWdef
  have hsupp : TorusPatterns.lozengePatternSupport W = periodicPatternSupport n Θ₁ Θ₂ Wt :=
    periodicTilePattern_support n Θ₁ Θ₂ Wt
  have hxW : ∃ e ∈ W, x ∈ e := by
    have hx' : x ∈ TorusPatterns.lozengePatternSupport W := by rw [hsupp]; exact hUn hx
    simpa only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion, Sym2.mem_toFinset] using hx'
  by_cases hr : r ≤ 16
  · refine ⟨W, hW, hxW, Nat.ceil_le.mpr ?_, hWE⟩
    have hR := sosLocality_radius_le_budget hβ
    have hRp : 0 ≤ historyRadius β := by unfold historyRadius; positivity
    have hm := mul_le_mul_of_nonneg_left hr hRp
    nlinarith
  · have hr' : 16 < r := lt_of_not_ge hr
    have hconnU : ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ Wt : Set _)).Connected := by
      rw [← hsupp]; exact hconn
    have h1 := sosCoveredDiameter_ge_of_connectionDiameter Un r hr' hd
    have h2 := periodicCoveredDiameter_mono hUn hconnU
    have h3 : r / 2 / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) := by
      rw [hsupp, show r / 2 / 2 = r / 4 by ring]
      exact h1.trans h2
    obtain ⟨W', hW', hxW', hcard, hW'E⟩ := hN n Θ₁ Θ₂ hn W x E (r / 2) hW hxW hWE h3
    refine ⟨W', hW', hxW', le_trans (Nat.ceil_mono (le_of_eq ?_)) hcard, hW'E⟩
    ring

end
end TiltedIsing.Impl.Interface
