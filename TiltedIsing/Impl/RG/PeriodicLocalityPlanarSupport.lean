-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarPhysicalActivity

/-! # Support adjacency in an embedded periodic chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: candidate supports, their local constraints, and their
separation use the covering square graph once the footprint is embedded.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance g101PlanarSupportQuotientEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- Projection of a chart support preserves its cardinality exactly. -/
theorem EmbeddedSupportChart.card_image {Q : FiniteTransverseQuotient}
    {S : Finset Square} (hS : EmbeddedSupportChart Q S) :
    (S.image (QuotientAddGroup.mk (s := Q.periods))).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  exact hS (support_mem_nbhd1 S hx) (support_mem_nbhd1 S hy) he

/-- On supported chart vertices the actual quotient star relation is the
covering star relation, with equality retained as in the quotient API. -/
theorem EmbeddedSupportChart.quotientSqStarAdj_iff {Q : FiniteTransverseQuotient}
    {S : Finset Square} (hS : EmbeddedSupportChart Q S) {x y : Square}
    (hx : x ∈ S) (hy : y ∈ S) :
    quotientSqStarAdj Q (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) ↔
      x = y ∨ SqStarAdj x y := by
  constructor
  · rintro (he | ⟨a,b,ha,hb,hab⟩)
    · exact Or.inl (hS (support_mem_nbhd1 S hx) (support_mem_nbhd1 S hy) he)
    · let z : Square := b-a+x
      have hxz : SqStarAdj x z := by
        obtain ⟨hne, hd⟩ := hab
        constructor
        · intro he
          have h1 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          apply hne
          dsimp [z] at h1 h2
          exact Prod.ext (by omega) (by omega)
        · have h1 : x.1-z.1 = a.1-b.1 := by dsimp [z]; ring
          have h2 : x.2-z.2 = a.2-b.2 := by dsimp [z]; ring
          rw [h1,h2]
          exact hd
      have hz : z ∈ nbhd1 (S : Set Square) :=
        nbhd1_of_eq_or_star S hx (Or.inr (show sqStarGraph.Adj _ _ from hxz).symm)
      have hzy : QuotientAddGroup.mk (s := Q.periods) z = QuotientAddGroup.mk y := by
        change QuotientAddGroup.mk (s := Q.periods) (b-a+x) = _
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, ha, hb]
        abel
      have he := hS hz (support_mem_nbhd1 S hy) hzy
      exact Or.inr (he ▸ hxz)
  · rintro (rfl | hxy)
    · exact Or.inl rfl
    · exact Or.inr ⟨x,y,rfl,rfl,hxy⟩

/-- Different subsets of one embedded chart have the same star-separation
test before and after projection. -/
theorem EmbeddedSupportChart.separated_iff {Q : FiniteTransverseQuotient}
    {S : Finset Square} (hS : EmbeddedSupportChart Q S) (D E : Finset Square)
    (hD : D ⊆ S) (hE : E ⊆ S) :
    (∀ x ∈ D, ∀ y ∈ E, ¬ quotientSqStarAdj Q
      (QuotientAddGroup.mk x) (QuotientAddGroup.mk y)) ↔
    (∀ x ∈ D, ∀ y ∈ E, ¬ (x = y ∨ SqStarAdj x y)) := by
  constructor <;> intro h x hx y hy
  · exact fun hadj => h x hx y hy ((hS.quotientSqStarAdj_iff (hD hx) (hE hy)).mpr hadj)
  · rw [hS.quotientSqStarAdj_iff (hD hx) (hE hy)]
    exact h x hx y hy

end
end TiltedIsing.Impl.RG

