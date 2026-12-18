-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleChosenBounds

/-! # Absolute interface marked insertion at the interface budget -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos
open scoped Classical BigOperators

noncomputable section

/-- The physical lozenge edge set of an interface RG witness candidate. -/
def interfaceRgWitnessEdges {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (W : RGTorusPattern T) :=
  periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL W.1)

/-- The interface witness family on the RG torus carrier, counted without duplicates. -/
def interfaceRgMarkedFamily {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) : Finset (RGTorusPattern T) :=
  Finset.univ.filter fun W =>
    interfaceRgWitnessEdges T hL W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂

/-- Every pattern with a nonzero chosen fat envelope is in the interface
marked family on the same RG torus (§4 [`sec:model-grassmann`]). -/
theorem interfaceRgMarkedFamily_mem_of_fatEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ, ∀ (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgChosenFatEnvelope U hn β t T hL P ≠ 0 →
      P ∈ interfaceRgMarkedFamily U β T hL := by
  obtain ⟨β₀, h⟩ := interfaceRgChosenFatEnvelope_support U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn hs hs₂ t T hL P hP => ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h β hβ hn hs hs₂ t T hL P hP⟩

/-- Every interface witness on the RG torus carrier satisfies the size condition at `B_I`. -/
theorem interfaceRgMarkedFamily_size {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    {W : RGTorusPattern T} (hW : W ∈ interfaceRgMarkedFamily U β T hL) :
    interfaceHistoryBudget β ≤ (rgTorusPatternSize W : ℝ) := by
  have hfamily := (Finset.mem_filter.mp hW).2
  have hB := (interfaceSixClassFamily_properties hfamily).1
  unfold interfaceRgWitnessEdges at hB
  rw [periodicTilePattern_card_black (hmsosRgPattern_black T n Θ₁ Θ₂ hL W.1),
    hmsosRgPattern_card] at hB
  exact hB

/-- The RG witness family has the rooted entropy bound of the physical interface family. -/
theorem interfaceRgMarkedFamily_rootedCount {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      Tendsto (markedWitnessUniformRate C c (interfaceWitnessConstantOf U)) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ+),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        interfaceHistoryBudget β ≤ (s : ℝ) →
        ((rgTorusRootedPatterns T root s
          (fun W => W ∈ interfaceRgMarkedFamily U β T hL)).ncard : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c (interfaceWitnessConstantOf U) β * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hrate, he⟩ := interfaceSixClassFamily_uniformEntropy U
  refine ⟨C, c, hC, hc, hrate, he.mono ?_⟩
  intro β hβ n Θ₁ Θ₂ T hL root s hsys hs
  obtain ⟨hfinite, hcount⟩ := hβ n Θ₁ Θ₂ s (rgQuotientVertexEquiv hL root) hsys hs
  let S := rgTorusRootedPatterns T root s (fun W => W ∈ interfaceRgMarkedFamily U β T hL)
  let e : S → rootedInterfaceWitnesses (interfaceWitnessConstantOf U) β n Θ₁ Θ₂ s
      (rgQuotientVertexEquiv hL root) := fun W =>
    ⟨interfaceRgWitnessEdges T hL W.1, (Finset.mem_filter.mp W.2.2.1).2,
      by
        unfold interfaceRgWitnessEdges
        rw [periodicTilePattern_card_black (hmsosRgPattern_black T n Θ₁ Θ₂ hL W.1.1),
          hmsosRgPattern_card]
        exact W.2.1,
      by
        letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
        unfold interfaceRgWitnessEdges
        rw [periodicTilePattern_support, hmsosRgPattern_support]
        exact Finset.mem_image.mpr ⟨root, W.2.2.2, rfl⟩⟩
  have hinj : Function.Injective e := by
    intro W W' he
    apply Subtype.ext
    apply Subtype.ext
    apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
    exact periodicTilePattern_injective_black
      (hmsosRgPattern_black T n Θ₁ Θ₂ hL W.1.1)
      (hmsosRgPattern_black T n Θ₁ Θ₂ hL W'.1.1) (congrArg Subtype.val he)
  letI := hfinite
  have hcard := Nat.card_le_card_of_injective e hinj
  have hS : S.ncard = Nat.card S := Set.ncard_eq_toFinset_card S (Set.toFinite S) |>.trans (by simp)
  change (S.ncard : ℝ) ≤ _
  rw [hS]
  exact (Nat.cast_le.mpr hcard).trans hcount

/-- Witnesses eligible for the interface insertion at root (x) and threshold (s),
using `𝒲_n^U` at the interface budget (§4 [`sec:model-grassmann`]). -/
def interfaceRgMarkedWitnessesIn {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (V : Finset (RGTorusEdgeOrbit T)) : Finset (RGTorusPattern T) :=
  (interfaceRgMarkedFamily U β T hL).filter fun W =>
    root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ V

/-- The absolute marked insertion for the corrected interface envelopes
(Definition 4.4 [`def:rg-witness`]). -/
def interfaceRgAbsoluteInsertion {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β t : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (V : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  ∑ W ∈ interfaceRgMarkedWitnessesIn U β T hL root s V,
    ∑ C ∈ Finset.univ.filter (IsRGMarkedOverlapFamily W.1 V),
      ∏ P ∈ C, ((interfaceRgChosenThinEnvelope U hn β t T hL P).toReal +
        (interfaceRgChosenFatEnvelope U hn β t T hL P).toReal)

/-- Every witness index of the interface insertion is an eligible member of `𝒲_n^U`,
and its marked union contains it and has size at least `max(s, B_I)`
(§4 [`sec:model-grassmann`]). -/
theorem interfaceRgAbsoluteInsertion_support {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (V : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T)
    (hW : W ∈ interfaceRgMarkedWitnessesIn U β T hL root s V) :
    interfaceRgWitnessEdges T hL W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ ∧
      root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧
      W.1 ⊆ V ∧ root ∈ rgTorusEdgeFamilySupport V ∧
      max (s : ℝ) (interfaceHistoryBudget β) ≤ (V.card : ℝ) := by
  obtain ⟨hmarked, hroot, hs, hWV⟩ := Finset.mem_filter.mp hW
  have hfamily := (Finset.mem_filter.mp hmarked).2
  have hB := interfaceRgMarkedFamily_size U β T hL hmarked
  have hle : rgTorusPatternSize W ≤ V.card := Finset.card_le_card hWV
  have hrootV : root ∈ rgTorusEdgeFamilySupport V := by
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hroot
    exact Finset.mem_biUnion.mpr ⟨e, hWV he, hx⟩
  exact ⟨hfamily, hroot, hs, hWV, hrootV,
    max_le (by exact_mod_cast hs.trans hle) (hB.trans (by exact_mod_cast hle))⟩

/-- A nonzero corrected insertion has an indexed collection with an eligible witness
and the required marked-union support. -/
theorem interfaceRgAbsoluteInsertion_support_of_ne_zero {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β t : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (V : Finset (RGTorusEdgeOrbit T))
    (h : interfaceRgAbsoluteInsertion U β t hn T hL root s V ≠ 0) :
    ∃ (W : RGTorusPattern T) (C : Finset (RGTorusPattern T)),
      IsRGMarkedOverlapFamily W.1 V C ∧
      interfaceRgWitnessEdges T hL W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ ∧
      root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧
      W.1 ⊆ V ∧ root ∈ rgTorusEdgeFamilySupport V ∧
      max (s : ℝ) (interfaceHistoryBudget β) ≤ (V.card : ℝ) := by
  by_contra hnone
  apply h
  unfold interfaceRgAbsoluteInsertion
  apply Finset.sum_eq_zero
  intro W hW
  apply Finset.sum_eq_zero
  intro C hC
  exact (hnone ⟨W, C, (Finset.mem_filter.mp hC).2,
    interfaceRgAbsoluteInsertion_support U β T hL root s V W hW⟩).elim

/-- The interface absolute insertion vanishes off the required marked support
(Definition 4.4 [`def:rg-witness`]). -/
theorem interfaceRgAbsoluteInsertion_vanishes {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β t : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (V : Finset (RGTorusEdgeOrbit T))
    (h : root ∉ rgTorusEdgeFamilySupport V ∨ (V.card : ℝ) < max (s : ℝ) (interfaceHistoryBudget β)) :
    interfaceRgAbsoluteInsertion U β t hn T hL root s V = 0 := by
  by_contra hne
  obtain ⟨W, C, hC, hW, hroot, hs, hWV, hx, hsize⟩ :=
    interfaceRgAbsoluteInsertion_support_of_ne_zero U β t hn T hL root s V hne
  exact h.elim (fun hnroot => hnroot hx) (fun hlt => (not_lt_of_ge hsize) hlt)

end

end TiltedIsing.Impl.RG

/-!
## `interfaceRgAbsoluteInsertion_support`

```lean
theorem interfaceRgAbsoluteInsertion_support {C₀ : ℕ} (U: InterfacePerturbation C₀)
 (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T: RGTorusShape)
 (hL: rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
 (root: QuotientHexVertex (rgPeriodLattice T.basis)) (s: ℕ)
 (V: Finset (RGTorusEdgeOrbit T)) (W: RGTorusPattern T)
 (hW: W ∈ interfaceRgMarkedWitnessesIn U β T hL root s V):
 interfaceRgWitnessEdges T hL W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ ∧
 root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧
 W.1 ⊆ V ∧ root ∈ rgTorusEdgeFamilySupport V ∧
 max (s: ℝ) (interfaceHistoryBudget β) ≤ (V.card: ℝ)
```

The quantified `W` ranges over the outer index of the actual insertion, so the conclusion applies to every inner collection
indexed by that witness. The first three conjuncts give membership in `𝒲_n^U`, the
specified root and the size threshold `s`. The last three conjuncts give witness
containment, root membership in the union and union size in §4 [`sec:model-grassmann`]. The budget is `interfaceHistoryBudget β`.
Neither the selector nor the proof imposes a diameter condition.
-/
