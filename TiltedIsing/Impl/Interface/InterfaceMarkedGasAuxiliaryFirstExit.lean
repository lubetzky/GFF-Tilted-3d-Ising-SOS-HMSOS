-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Tetris.FirstExit

/-! # First-exit test for the selected auxiliary interface

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. Inside a selected patch follow its
original path. At the first exit the new reference agrees with the old
configuration, and the graph column supplies the appropriate tail.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def auxiliarySameSignPath (σ : Cube → Bool) (b : Bool) (c d : Cube) : Prop :=
  Relation.ReflTransGen (fun u v => σ u = b ∧ σ v = b ∧ TiltedIsing.StarAdj u v) c d

private def auxiliarySignTail (σ : Cube → Bool) (b : Bool) (c : Cube) : Prop :=
  if b then InOccupiedLowerTail σ c else InVacantUpperTail σ c

private theorem auxiliarySignTail_transfer {σ ρ : Cube → Bool} {b : Bool} {c : Cube}
    (h : auxiliarySignTail σ b c)
    (he : ∀ z : ℤ, σ (c.1, c.2.1, z) = ρ (c.1, c.2.1, z)) :
    auxiliarySignTail ρ b c := by
  cases b <;> simp only [auxiliarySignTail, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  all_goals
    obtain ⟨x, z, hx₁, hx₂, hz, hf⟩ := h
    refine ⟨x, z, hx₁, hx₂, hz, fun y hy => ?_⟩
    rw [hx₁, hx₂] at he
    exact (he y).symm.trans (hf y hy)

private theorem auxiliaryGraph_signTail {σ : Cube → Bool} (h : IsGraphConfiguration σ)
    {b : Bool} {c : Cube} (hc : σ c = b) : auxiliarySignTail σ b c := by
  let x : Square := (c.1, c.2.1)
  have hspin : decide (c.2.2 < TiltedIsing.columnHeight σ x) = b :=
    (h x c.2.2).symm.trans hc
  cases b
  · have hh : TiltedIsing.columnHeight σ x ≤ c.2.2 := by
      simpa only [decide_eq_false_iff_not, not_lt] using hspin
    exact ⟨x, TiltedIsing.columnHeight σ x, rfl, rfl, hh,
      fun z hz => (h x z).trans (decide_eq_false (not_lt.mpr hz))⟩
  · have hh : c.2.2 < TiltedIsing.columnHeight σ x := of_decide_eq_true hspin
    exact ⟨x, TiltedIsing.columnHeight σ x, rfl, rfl, hh,
      fun z hz => (h x z).trans (decide_eq_true hz)⟩

private theorem auxiliaryPlaneNoBubble_of_local_patches
    {A : Type} (D : A → Set Square) (σ ρ : Cube → Bool) (patch : A → Cube → Bool)
    (hEnds : HasVerticalEnds σ) (hGraph : IsGraphConfiguration ρ)
    (hPatch : ∀ a, PlaneNoBubble (patch a))
    (hIn : ∀ a c, squareOfCube c ∈ D a → σ c = patch a c)
    (hOut : ∀ c, (∀ a, squareOfCube c ∉ D a) → σ c = ρ c)
    (hExit : ∀ a c d, squareOfCube c ∈ D a → squareOfCube d ∉ D a →
      TiltedIsing.StarAdj c d → (∀ e, squareOfCube d ∉ D e) ∧ σ d = patch a d) :
    PlaneNoBubble σ := by
  have hoff (c : Cube) (hout : ∀ a, squareOfCube c ∉ D a) (b : Bool)
      (hc : σ c = b) : auxiliarySignTail σ b c := by
    apply auxiliarySignTail_transfer (auxiliaryGraph_signTail hGraph ((hOut c hout).symm.trans hc))
    intro z
    exact (hOut (c.1, c.2.1, z) hout).symm
  have reach (b : Bool) (c : Cube) (hc : σ c = b) :
      ∃ d, auxiliarySameSignPath σ b c d ∧ auxiliarySignTail σ b d := by
    by_cases hs : ∃ a, squareOfCube c ∈ D a
    · obtain ⟨a, ha⟩ := hs
      have hca : patch a c = b := (hIn a c ha).symm.trans hc
      obtain ⟨d, hd, htail⟩ : ∃ d, auxiliarySameSignPath (patch a) b c d ∧
          auxiliarySignTail (patch a) b d := by
        cases b
        · exact (hPatch a).2.2 c hca
        · exact (hPatch a).2.1 c hca
      have follow (e : Cube) (hp : auxiliarySameSignPath (patch a) b c e) :
          (auxiliarySameSignPath σ b c e ∧ squareOfCube e ∈ D a) ∨
          ∃ f, auxiliarySameSignPath σ b c f ∧ auxiliarySignTail σ b f := by
        induction hp with
        | refl => exact Or.inl ⟨.refl, ha⟩
        | @tail f g p hfg ih =>
          rcases ih with ⟨hf, hfD⟩ | hdone
          · have hfσ := (hIn a f hfD).trans hfg.1
            by_cases hgD : squareOfCube g ∈ D a
            · exact Or.inl ⟨.tail hf ⟨hfσ, (hIn a g hgD).trans hfg.2.1, hfg.2.2⟩, hgD⟩
            · obtain ⟨hgAll, hgσ⟩ := hExit a f g hfD hgD hfg.2.2
              have hgb := hgσ.trans hfg.2.1
              exact Or.inr ⟨g, .tail hf ⟨hfσ, hgb, hfg.2.2⟩, hoff g hgAll b hgb⟩
          · exact Or.inr hdone
      rcases follow d hd with ⟨hp, hdD⟩ | hdone
      · refine ⟨d, hp, auxiliarySignTail_transfer htail ?_⟩
        intro z
        exact (hIn a (d.1, d.2.1, z) hdD).symm
      · exact hdone
    · exact ⟨c, .refl, hoff c (fun a ha => hs ⟨a, ha⟩) b hc⟩
  exact ⟨hEnds, reach true, reach false⟩

/-- A selected family of vertical patches with unchanged surrounding reference columns
is bubble-free on the cover, even when its support winds around the matching cylinder. -/
theorem cylVerticalRebase_planeNoBubble {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}
    {τ ρ : Cube → Bool} (G : Finset (CylAxisDefect P 2 τ))
    (hG : CylAxisDefectFamilySeparated G)
    (hGraph : IsGraphConfiguration ρ)
    (hEnds : HasVerticalEnds (rebaseCylAxisDefectPatch G hG ρ))
    (hLocal : ∀ d ∈ G, ∀ c : Cube,
      squareOfCube c ∈ nbhd2 (cylAxisSupportLift P 2 d.support) → ρ c = τ c) :
    PlaneNoBubble (rebaseCylAxisDefectPatch G hG ρ) := by
  let D := fun a : ↥G => cylAxisSupportLift P 2 a.1.support
  let σ := rebaseCylAxisDefectPatch G hG ρ
  have hon (a : ↥G) (c : Cube) (hc : squareOfCube c ∈ D a) :
      σ c = a.1.configuration c := by
    change axisPlanePoint 2 c ∈ cylAxisSupportLift P 2 a.1.support at hc
    change rebaseCylAxisDefectPatch G hG ρ c = _
    rw [rebaseCylAxisDefectPatch, ite_eq_left ⟨a.1, a.2, hc⟩]
    exact combineCylAxisDefectFamily_eq_on_support G hG a.1 a.2 c hc
  have hoff (c : Cube) (hc : ∀ a : ↥G, squareOfCube c ∉ D a) : σ c = ρ c := by
    exact ite_eq_right (fun ⟨d, hd, hdc⟩ => hc ⟨d, hd⟩ hdc)
  refine auxiliaryPlaneNoBubble_of_local_patches D σ ρ (fun a => a.1.configuration)
    hEnds hGraph (fun a => a.1.periodicBubbleFree.2) hon hoff ?_
  intro a c d hc hd hAdj
  have hSq := starAdj_squareProjection hAdj
  have hdAll (e : ↥G) : squareOfCube d ∉ D e := by
    intro he
    have hne : a.1 ≠ e.1 := fun h => hd ((Subtype.ext h : a = e) ▸ he)
    apply hG _ a.2 _ e.2 hne _ hc _ he
    rcases hSq with h | h
    · exact Or.inl (congrArg QuotientAddGroup.mk h)
    · exact Or.inr ⟨_, _, rfl, rfl, h⟩
  have hnear : squareOfCube d ∈ nbhd2 (D a) := by
    apply mem_nbhd2_of_sqStarDist_le hc
    rcases hSq with h | h
    · simp [← h, sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm h).2]
      decide
  exact ⟨hdAll, (hoff d hdAll).trans
    ((hLocal a.1 a.2 d hnear).trans (cylDefect_eq_off_support a.1 d hd).symm)⟩

/-- Every restriction of an actual active auxiliary history passes the vertical
plane no-bubble test on its own matching cylinder. -/
theorem auxiliaryRestrictedInterface_planeNoBubble {S : InterfaceMatchingSector}
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop) :
    PlaneNoBubble (cylInterfaceRestrictedInterface X.history keep) := by
  apply cylVerticalRebase_planeNoBubble
  · exact isGraphConfiguration_of_antitone2_ends (auxiliaryRestrictedLower_orders X keep).2.2
      (auxiliaryRestrictedLower_verticalEnds X keep hS).2
  · exact auxiliaryRestrictedInterface_verticalEnds hS X keep
  · intro d hd c hc
    obtain ⟨hdF, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact (auxiliaryRestrictedLower_neighborhood_eq X hS keep ⟨d, hdF⟩ hdKeep
      (squareOfCube c) hc c.2.2).2

end
end TiltedIsing.Impl.Interface
