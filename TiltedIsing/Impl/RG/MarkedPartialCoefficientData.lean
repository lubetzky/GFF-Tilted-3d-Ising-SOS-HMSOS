-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialFamilyData

/-! # Nonzero fat merged coefficients supply the unrestricted geometry

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. All summand extraction, constituent presentations and
mass bounds are discharged on the full connected partial-matching carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance partialCoefficientDataTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual merged-fat coefficients yield the unrestricted constituent
presentation data, with every constant before β, periods and supports. -/
theorem periodicMarkedFatCoefficient_partialData (K : ℝ) (hK : 0 ≤ K) :
    ∃ K' c : ℝ, 0 ≤ K' ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      PeriodicBlackAnchored U →
      TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
      Nonempty (PartialMarkedUnionData n Θ₁ Θ₂ (historyRadius β)
        (K'*(historyThinThreshold β+historyLength β/historyBudget β))
        (K'*historyRadius β^2/historyLength β) (historyThinThreshold β) 2
        (periodicTilePattern n Θ₁ Θ₂ U) root) := by
  obtain ⟨C,c,hC,hc,h⟩ := periodicMarkedFatCoefficient_constituents
  let K' := max K C
  refine ⟨K',c,hK.trans (le_max_left _ _),hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with β hβ hβ0
  obtain ⟨hR,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s U hU hmatch hconn hsys hfat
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
  exact partialMarkedFamilyUnion_data n Θ₁ Θ₂ K' β U G P hU hmatch hdecomp hmem hsum hG
    root (periodicPatternSupport_mono hdata.1 hdata.2.2.1) hconn

end
end TiltedIsing.Impl.RG

