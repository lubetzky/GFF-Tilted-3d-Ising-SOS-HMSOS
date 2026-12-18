-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityTwoCopyIndex
public import TiltedIsing.Impl.Sos.ConditionalLocalityLaws

/-! # The actual connected union supplied by a switching exception
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Components are selected from the present complete
history types, separately restricted in each color, with no loss of marks.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance connectionTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance connectionVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

local instance connectionTypeEq : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

/-- Triangle union of an indexed pair of actual complete collections. -/
def sosCompleteTwoCopySupport (p : SosCompleteTwoCopyIndex B φ hφ) :=
  periodicPatternSupport n Θ₁ Θ₂ (sosCompleteTwoCopyTiles B φ hφ p)

/-- Restrict each color to one common component of the present union. -/
def sosCompletePresentComponent (p : SosCompleteTwoCopyIndex B φ hφ)
    (a : SosOverlapComponent B φ hφ) : SosCompleteTwoCopyIndex B φ hφ := by
  let C := Overlap.TypeGas.presentComponent (G := sosOverlapGasCarrier B φ hφ) (p.1.1 ∪ p.2.1) a
  exact (⟨p.1.1 ∩ C, p.1.2.mono (fun _ h => (Finset.mem_inter.mp h).1)⟩,
    ⟨p.2.1 ∩ C,p.2.2.mono (fun _ h => (Finset.mem_inter.mp h).1)⟩)

/-- A selected component is present in each color in which it originally occurred. -/
theorem sosCompletePresentComponent_union (p : SosCompleteTwoCopyIndex B φ hφ)
    (a : SosOverlapComponent B φ hφ) :
    (sosCompletePresentComponent B φ hφ p a).1.1 ∪
      (sosCompletePresentComponent B φ hφ p a).2.1 =
      Overlap.TypeGas.presentComponent (G := sosOverlapGasCarrier B φ hφ) (p.1.1 ∪ p.2.1) a := by
  ext d
  simp only [sosCompletePresentComponent, Finset.mem_union,Finset.mem_inter,
    Overlap.TypeGas.presentComponent,Finset.mem_filter]
  tauto

/-- The two equivalent ways to take the actual union of triangle supports. -/
theorem sosCompleteTypeUnion_support (F : Finset (SosOverlapComponent B φ hφ)) :
    (periodicPatternSupport n Θ₁ Θ₂ (F.biUnion Sigma.fst) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      ⋃ d ∈ (F : Set (SosOverlapComponent B φ hφ)),
        (periodicPatternSupport n Θ₁ Θ₂ d.1 : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
  ext x
  simp only [Finset.mem_coe,periodicPatternSupport,Finset.mem_biUnion,Set.mem_iUnion]
  constructor
  · rintro ⟨t,⟨d,hd,ht⟩,hx⟩
    exact ⟨d,hd,t,ht,hx⟩
  · rintro ⟨d,hd,t,ht,hx⟩
    exact ⟨t,⟨d,hd,ht⟩,hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The entire chosen component has connected physical triangle union,
including noncontractible components. -/
theorem sosCompletePresentComponent_connected (p : SosCompleteTwoCopyIndex B φ hφ)
    (a : SosOverlapComponent B φ hφ) (ha : a ∈ p.1.1 ∪ p.2.1) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (sosCompleteTwoCopySupport B φ hφ (sosCompletePresentComponent B φ hφ p a) : Set _)).Connected := by
  unfold sosCompleteTwoCopySupport sosCompleteTwoCopyTiles
  rw [sosCompletePresentComponent_union]
  rw [sosCompleteTypeUnion_support B φ hφ]
  apply Overlap.TypeGas.presentComponent_carrier_connected (G := sosOverlapGasCarrier B φ hφ)
    (honeycombTorus n Θ₁ Θ₂)
    (fun d => (periodicPatternSupport n Θ₁ Θ₂ d.1 : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
  · intro d
    exact sosEnlargedSummand_pattern_connected B d.2.1 d.1 d.2.2
  · intro d e h
    change ¬ Disjoint d.1 e.1 at h
    obtain ⟨t,ht,hs⟩ := Finset.not_disjoint_iff.mp h
    refine ⟨t.1,?_,?_⟩
    · change t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ d.1
      simp only [periodicPatternSupport,Finset.mem_biUnion]
      exact ⟨t,ht,by simp⟩
    · change t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ e.1
      simp only [periodicPatternSupport,Finset.mem_biUnion]
      exact ⟨t,hs,by simp⟩
  · exact ha

/-- Every type in the chosen overlap component contributes all its triangles. -/
theorem sosCompletePresentComponent_contains (p : SosCompleteTwoCopyIndex B φ hφ)
    (a d : SosOverlapComponent B φ hφ)
    (hd : d ∈ Overlap.TypeGas.presentComponent (G := sosOverlapGasCarrier B φ hφ) (p.1.1 ∪ p.2.1) a) :
    periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆
      sosCompleteTwoCopySupport B φ hφ (sosCompletePresentComponent B φ hφ p a) := by
  apply TiltedIsing.Impl.Lozenge.periodicPatternSupport_mono n Θ₁ Θ₂
  unfold sosCompleteTwoCopyTiles
  rw [sosCompletePresentComponent_union]
  exact Finset.subset_biUnion_of_mem Sigma.fst hd

/-- A complete switching exception supplies a connected physical union
containing an observed triangle and a triangle outside the allowed window. -/
theorem sosConditionalLocality_exceptionalUnion
    (A V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (p : Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) Set.univ
      {d | periodicPatternSupport n Θ₁ Θ₂ d.1 ⊆ V})
    (hex : Overlap.TypeGas.gasSwitchExceptional (sosObservedComponentTypes B φ hφ A) p) :
    ∃ ξ : SosCompleteTwoCopyIndex B φ hφ,
      ξ.1.1 ⊆ p.1.1.1 ∧ ξ.2.1 ⊆ p.2.1.1 ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ ξ : Set _)).Connected ∧
      ∃ x ∈ A, x ∈ sosCompleteTwoCopySupport B φ hφ ξ ∧
        ∃ y ∈ sosCompleteTwoCopySupport B φ hφ ξ, y ∉ V := by
  obtain ⟨a,b,ha,haU,hbad,hb⟩ := Overlap.TypeGas.exceptional_presentComponent _ p hex
  let q : SosCompleteTwoCopyIndex B φ hφ := (p.1.1,p.2.1)
  let ξ := sosCompletePresentComponent B φ hφ q a
  have haC : a ∈ Overlap.TypeGas.presentComponent (G := sosOverlapGasCarrier B φ hφ)
      (q.1.1 ∪ q.2.1) a := Finset.mem_filter.mpr
    ⟨haU,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hxA : ¬ Disjoint (periodicPatternSupport n Θ₁ Θ₂ a.1) A := ha
  obtain ⟨x,hxa,hxA⟩ := Finset.not_disjoint_iff.mp hxA
  have hbV : ¬ periodicPatternSupport n Θ₁ Θ₂ b.1 ⊆ V := by
    intro h
    exact hbad ⟨Set.mem_univ _,h⟩
  obtain ⟨y,hy,hyV⟩ := Finset.not_subset.mp hbV
  exact ⟨ξ,Finset.inter_subset_left,Finset.inter_subset_left,
    sosCompletePresentComponent_connected B φ hφ q a haU,x,hxA,
    sosCompletePresentComponent_contains B φ hφ q a a haC hxa,y,
    sosCompletePresentComponent_contains B φ hφ q a b hb hy,hyV⟩

end
end TiltedIsing.Impl.Sos
end
