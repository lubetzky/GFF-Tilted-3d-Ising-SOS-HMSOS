-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PeriodicHistoryDecoratedCollections
public import TiltedIsing.Impl.Sos.ConditionalLocalityUnionPresentation

/-! # Actual complete histories in two copies of the SOS pattern gas
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Each present pattern has its complete connected
history. Disjointness is imposed separately in each copy; different
copies can overlap. Thin content is computed from the source test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance twoCopyTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Two actual internally disjoint collections, with their full history
marks and source thin/fat tests, rather than assumed geometric presentations. -/
structure SosLocalityTwoCopyFamily {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) where
  patterns : Fin 2 → Finset (Finset (PeriodicTile n Θ₁ Θ₂))
  disjoint : ∀ j, (patterns j : Set (Finset (PeriodicTile n Θ₁ Θ₂))).Pairwise Disjoint
  history : ∀ j, ∀ P ∈ patterns j, SosPeriodicContributingHistory B φ hφ P

namespace SosLocalityTwoCopyFamily
variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β}
  {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  (D : SosLocalityTwoCopyFamily B φ hφ)

/-- A present pattern retains its copy number; a shared pattern is counted
once in each copy as required by the enhanced budget. -/
abbrev Member := Σ j : Fin 2, ↥(D.patterns j)

def pattern (i : D.Member) : Finset (PeriodicTile n Θ₁ Θ₂) := i.2.1

def mark (i : D.Member) : SosPeriodicContributingHistory B φ hφ (D.pattern i) :=
  D.history i.1 i.2.1 i.2.2

def isThin (i : D.Member) : Prop := sosEnlargedSummandIsThin β (D.mark i).1 (D.pattern i)

def union : Finset (PeriodicTile n Θ₁ Θ₂) := Finset.univ.biUnion D.pattern

def thinMass : ℝ := ∑ i : D.Member, if D.isThin i then (D.pattern i).card else 0

def thinTiles : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (Finset.univ.filter D.isThin).biUnion D.pattern

abbrev FatMember := {i : D.Member // ¬ D.isThin i}

theorem pattern_subset_union (i : D.Member) : D.pattern i ⊆ D.union :=
  Finset.subset_biUnion_of_mem D.pattern (Finset.mem_univ i)

theorem totalMass_le : (∑ i : D.Member, ((D.pattern i).card : ℝ)) ≤ 2 * D.union.card := by
  have hcopy (j : Fin 2) : (∑ P ∈ D.patterns j, (P.card : ℝ)) ≤ D.union.card := by
    have hc : (D.patterns j).biUnion id ⊆ D.union := by
      intro t ht
      obtain ⟨P,hP,ht⟩ := Finset.mem_biUnion.mp ht
      exact D.pattern_subset_union ⟨j,⟨P,hP⟩⟩ ht
    have hh : ((D.patterns j).biUnion id).card = ∑ P ∈ D.patterns j, P.card :=
      Finset.card_biUnion (D.disjoint j)
    have hs := Finset.card_le_card hc
    rw [hh] at hs
    exact_mod_cast hs
  have he : (∑ i : D.Member, ((D.pattern i).card : ℝ)) =
      ∑ j : Fin 2, ∑ P ∈ D.patterns j, (P.card : ℝ) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j hj
    change (∑ P ∈ (D.patterns j).attach, ((P.val).card : ℝ)) = _
    exact Finset.sum_attach (D.patterns j) (fun P : Finset (PeriodicTile n Θ₁ Θ₂) => (P.card : ℝ))
  rw [he,Fin.sum_univ_two]
  linarith [hcopy 0,hcopy 1]

theorem thinTiles_card_le : (D.thinTiles.card : ℝ) ≤ D.thinMass := by
  have hh := Finset.card_biUnion_le (s := Finset.univ.filter D.isThin) (t := D.pattern)
  have he : D.thinMass = ∑ i ∈ Finset.univ.filter D.isThin, ((D.pattern i).card : ℝ) := by
    simp [thinMass,Finset.sum_filter]
  rw [he]
  exact_mod_cast hh

theorem exists_fat_of_thinMass_lt (h : D.thinMass < D.union.card) : Nonempty D.FatMember := by
  by_contra hn
  have ht : ∀ i : D.Member, D.isThin i := by
    intro i
    by_contra hi
    exact hn ⟨⟨i,hi⟩⟩
  have hh := Finset.card_biUnion_le (s := Finset.univ) (t := D.pattern)
  have he : D.thinMass = ∑ i : D.Member, ((D.pattern i).card : ℝ) := by
    simp only [thinMass,if_pos (ht _)]
  have hle : (D.union.card : ℝ) ≤ ∑ i : D.Member, ((D.pattern i).card : ℝ) := by
    exact_mod_cast hh
  linarith

end SosLocalityTwoCopyFamily
end
end TiltedIsing.Impl.Sos
end
