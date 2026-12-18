-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityCollectionBudget
public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessBudget
public import TiltedIsing.Impl.Sos.OverlapGasComponents

/-! # Exact two-copy indices for complete SOS histories
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Internal histories and thin labels stay in the index.
The equivalent source family is constructed from those same histories.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance twoCopyIndexTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

abbrev SosCompleteTwoCopyIndex :=
  Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ) ×
  Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ)

local instance twoCopyIndexTypeEq : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

/-- The physical tile union of a complete two-copy collection. -/
def sosCompleteTwoCopyTiles (p : SosCompleteTwoCopyIndex B φ hφ) :
    Finset (PeriodicTile n Θ₁ Θ₂) := (p.1.1 ∪ p.2.1).biUnion Sigma.fst

/-- Total thin size in both copies; repeated components retain both colors. -/
def sosCompleteTwoCopyThinSize (p : SosCompleteTwoCopyIndex B φ hφ) : ℝ :=
  (∑ d ∈ p.1.1, sosComponentThinSize B φ hφ d) +
  ∑ d ∈ p.2.1, sosComponentThinSize B φ hφ d

/-- The literal source family attached to two decorated collections. -/
def sosTwoCopyFamilyOfCollections
    (F : Fin 2 → SosPeriodicDecoratedCollection B φ hφ) : SosLocalityTwoCopyFamily B φ hφ where
  patterns j := (F j).1.1
  disjoint j := (F j).1.2
  history j P hP := (F j).2 ⟨P,hP⟩

/-- Recover the original pattern-indexed decorations from the full types. -/
def sosCompleteTwoCopySource (p : SosCompleteTwoCopyIndex B φ hφ) : SosLocalityTwoCopyFamily B φ hφ :=
  sosTwoCopyFamilyOfCollections B φ hφ (fun j =>
    (decoratedOverlapFamilyEquiv (SosOverlapComponentAt B φ hφ)
      (sosOverlapComponent_pattern_nonempty B φ hφ)).symm (if j = 0 then p.1 else p.2))

set_option backward.isDefEq.respectTransparency false in
/-- A decorated family sums any full-type statistic without changing it. -/
theorem decoratedOverlapFamily_sum {δ : Type} [DecidableEq δ]
    (α : Finset δ → Type) (d : DecoratedOverlapCollection α)
    (f : DecoratedOverlapType α → ℝ) :
    (∑ x ∈ (decoratedOverlapFamily α d).1, f x) =
      ∑ P : ↥d.1.1, f ⟨P.1,d.2 P⟩ := by
  change (∑ x ∈ d.1.1.attach.map ⟨(fun P => (⟨P.1,d.2 P⟩ : DecoratedOverlapType α)),
    fun P Q he => Subtype.ext (congrArg Sigma.fst he)⟩, f x) = _
  rw [Finset.sum_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact source thin content of the complete two-copy index. -/
theorem sosCompleteTwoCopySource_thinSize (p : SosCompleteTwoCopyIndex B φ hφ) :
    (sosCompleteTwoCopySource B φ hφ p).thinMass = sosCompleteTwoCopyThinSize B φ hφ p := by
  let e := decoratedOverlapFamilyEquiv (SosOverlapComponentAt B φ hφ)
    (sosOverlapComponent_pattern_nonempty B φ hφ)
  have hs (F : Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ)) :
      (∑ P : ↥(e.symm F).1.1, sosComponentThinSize B φ hφ ⟨P.1,(e.symm F).2 P⟩) =
        ∑ d ∈ F.1, sosComponentThinSize B φ hφ d := by
    rw [← decoratedOverlapFamily_sum]
    change (∑ d ∈ (e (e.symm F)).1, _) = _
    rw [e.apply_symm_apply]
    rfl
  unfold SosLocalityTwoCopyFamily.thinMass
  rw [Fintype.sum_sigma,Fin.sum_univ_two]
  change (∑ P : ↥(e.symm p.1).1.1, sosComponentThinSize B φ hφ ⟨P.1,(e.symm p.1).2 P⟩) +
    (∑ P : ↥(e.symm p.2).1.1, sosComponentThinSize B φ hφ ⟨P.1,(e.symm p.2).2 P⟩) = _
  rw [hs,hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact tile union of the source family recovered from complete types. -/
theorem sosCompleteTwoCopySource_union (p : SosCompleteTwoCopyIndex B φ hφ) :
    (sosCompleteTwoCopySource B φ hφ p).union = sosCompleteTwoCopyTiles B φ hφ p := by
  let e := decoratedOverlapFamilyEquiv (SosOverlapComponentAt B φ hφ)
    (sosOverlapComponent_pattern_nonempty B φ hφ)
  have hp (F : Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ)) :
      F.1.image Sigma.fst = (e.symm F).1.1 := by
    rw [← decoratedOverlapFamily_patterns (SosOverlapComponentAt B φ hφ) (e.symm F)]
    change F.1.image Sigma.fst = (e (e.symm F)).1.image Sigma.fst
    rw [e.apply_symm_apply]
  ext t
  simp only [SosLocalityTwoCopyFamily.union,Finset.mem_biUnion,Finset.mem_univ,true_and,
    sosCompleteTwoCopyTiles,Finset.mem_union,SosLocalityTwoCopyFamily.pattern]
  constructor
  · rintro ⟨⟨j,P⟩,ht⟩
    fin_cases j
    · have hP : P.1 ∈ p.1.1.image Sigma.fst := by rw [hp]; exact P.2
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hP
      exact ⟨d,Or.inl hd,he.symm ▸ ht⟩
    · have hP : P.1 ∈ p.2.1.image Sigma.fst := by rw [hp]; exact P.2
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hP
      exact ⟨d,Or.inr hd,he.symm ▸ ht⟩
  · rintro ⟨d,hd,ht⟩
    rcases hd with hd | hd
    · have hP : d.1 ∈ (e.symm p.1).1.1 := by rw [← hp]; exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
      exact ⟨⟨0,⟨d.1,hP⟩⟩,ht⟩
    · have hP : d.1 ∈ (e.symm p.2).1.1 := by rw [← hp]; exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
      exact ⟨⟨1,⟨d.1,hP⟩⟩,ht⟩

end
end TiltedIsing.Impl.Sos
end
