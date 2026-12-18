-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialNetUnions

/-! # Actual merged-fat coefficients on arbitrary partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The coefficient summand supplies all constituent
presentations, and the final support requires no common reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance partialMergedTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The physical merged-fatness clause on all partial matchings, with
its decomposition and fat constituent geometry discharged internally. -/
theorem periodicMarkedFatCoefficient_isFatTorus_partialMatching (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      PeriodicBlackAnchored U →
      TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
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
  intro n Θ₁ Θ₂ ρ root s U hU hmatch hsys hfat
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
  exact markedFamilyUnion_isFatTorus_partialMatching n Θ₁ Θ₂ K' β (hK.trans (le_max_left _ _))
    hβ0 hR U G P hU hmatch hdecomp hmem hsum hG

end
end TiltedIsing.Impl.RG

