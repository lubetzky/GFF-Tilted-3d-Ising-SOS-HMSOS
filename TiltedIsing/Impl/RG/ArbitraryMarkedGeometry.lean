-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedActivity
public import TiltedIsing.Impl.RG.PeriodicMarkedFatPresentation

/-! # Six-class geometry for arbitrary nonnegative envelopes

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Nonzero factors supply input geometry, and a contributing
fat label supplies the small remainder. No physical coefficient is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance arbitraryMarkedGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryMarkedGeometryVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Arbitrary fat summands inherit both six-class geometry and fatness. -/
theorem arbitraryMarkedFatCoefficient_geometry {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (hK : 0 ≤ K) (hβ0 : 0 ≤ β) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hcf : ∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hU : (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected)
    (hfat : arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0) :
    periodicTilePattern n Θ₁ Θ₂ U ∈ markedWitnessFamily (12*K+1) β n Θ₁ Θ₂ ∧
    ∃ (he : 0 < markedMergedFatnessError K β) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨markedMergedFatnessError K β,he⟩ ⟨historyRadius β / 2,hr⟩ := by
  obtain ⟨j,hj,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfat
  obtain ⟨hj,hm⟩ := Finset.mem_filter.mp hj
  have hm : periodicMarkedLabelMass j < historyThinThreshold β * U.card := lt_of_not_ge hm
  have hW := (periodicMarkedLabel_data hj).2.1
  have hs := periodicMarkedLabel_fat_sizeSum_le hj
  have hF (P) (hP : P ∈ j.2.1 \ j.2.2) :
      periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂ := by
    apply hcf P (periodicMarkedLabel_fat_pattern hj hP).2
    have hn : (cf P : ℝ) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2) P hP
    exact fun hz => hn (by rw [hz]; rfl)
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
      markedWitnessFamily K β n Θ₁ Θ₂ := by
    cases o with
    | none => exact hW
    | some Q => exact hF Q.val Q.property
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
  exact ⟨markedPhysicalFamilyUnion_mem n Θ₁ Θ₂ K β hK hβ0 φ U G P hU
    hdecomp hmem hsum hG root (periodicPatternSupport_mono hdata.1 hdata.2.2.1) hconn,
    markedFamilyUnion_isFatTorus n Θ₁ Θ₂ K β hK hβ0 hR φ U G P hU hdecomp hmem hsum hG⟩

end
end TiltedIsing.Impl.RG
end
