-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelLift
import TiltedIsing.Impl.Lozenge.GeometryPatternTranslate

/-! # Eligible auxiliary contact labels on a common pattern -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

/-- Every triangle of a connected quotient pattern has a representative in
any chosen component of its planar lift. -/
theorem liftComponent_projects_onto_support {Λ : AddSubgroup HexCoord}
    (P : TorusPartialMatching Λ)
    (hconn : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) {q : QuotientHexVertex Λ} (hq : q ∈ P.support) :
    ∃ v ∈ P.liftComponent root, quotientHex Λ v = q := by
  let r : P.support := ⟨quotientHex Λ root.val, root.property⟩
  have hw := hconn.preconnected r ⟨q, hq⟩
  obtain ⟨w⟩ := hw
  suffices hlift : ∀ (a b : P.support), ((quotientHoneycomb Λ).induce P.support).Walk a b →
      ∀ v ∈ P.liftComponent root, quotientHex Λ v = a.val →
        ∃ u ∈ P.liftComponent root, quotientHex Λ u = b.val by
    exact hlift _ _ w root.val ⟨root.property, SimpleGraph.Reachable.refl _⟩ rfl
  intro a b p
  induction p with
  | nil => exact fun v hv h => ⟨v, hv, h⟩
  | @cons a b c hab p ih =>
    intro v hv he
    obtain ⟨i, hi⟩ : ∃ i, b.val = quotientNeighbor Λ a.val i := hab
    let u := lozengeNeighbor v i
    have hu : quotientHex Λ u = b.val :=
      (quotientNeighbor_mk Λ v i).symm.trans ((congrArg (fun w => quotientNeighbor Λ w i) he).trans hi.symm)
    have hmem : u ∈ P.liftSupport := by
      change quotientHex Λ u ∈ P.support
      rw [hu]
      exact b.property
    have hadj : honeycomb.Adj v u := by
      rcases v with ⟨p, color⟩
      cases color
      · exact (honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩
      · exact (honeycomb_adj_black_iff p _).mpr ⟨i, rfl⟩
    obtain ⟨hv, hr⟩ := hv
    have hp : ((honeycomb.induce P.liftSupport).Adj ⟨v, hv⟩ ⟨u, hmem⟩) := hadj
    exact ih u ⟨hmem, hr.trans hp.reachable⟩ hu

/-- An actual auxiliary carrier lies over the chosen lifted component of
a connected pattern exactly when its quotient triangles lie in that
pattern. This discharges the lifted-component test for the anchored
label equivalence (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLabelOverPattern_iff {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s))
    {Λ : AddSubgroup HexCoord} (P : TorusPartialMatching Λ)
    (hconn : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport) :
    (∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some s) x) ⊆
      P.liftComponent root) ↔
    quotientHex Λ '' U.projectedCarrier (some s) x ⊆ P.support := by
  let C := U.projectedCarrier (some s) x
  constructor
  · rintro ⟨d, hd⟩ _ ⟨v, hv, rfl⟩
    have hm := (hd (show translateHex d.val v ∈ interfaceTranslateHexSet d.val C from ⟨v, hv, rfl⟩)).1
    change quotientHex Λ (translateHex d.val v) ∈ P.support at hm
    simpa only [quotientHex_translate_period d.property] using hm
  · intro hc
    obtain ⟨hne, hpaths⟩ := auxiliaryProjectedCarrier_planarConnected U s x
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, hw, he⟩ := liftComponent_projects_onto_support P hconn root
      (hc (Set.mem_image_of_mem _ hv))
    obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff Λ w v).mp he
    let d : Λ := ⟨w.1 - v.1, hd⟩
    have hshift : translateHex d.val v = w := by
      apply Prod.ext
      · change v.1 + (w.1 - v.1) = w.1
        abel
      · exact hcolor.symm
    have hmem {u : HexVertex} (hu : u ∈ C) : translateHex d.val u ∈ P.liftSupport := by
      change quotientHex Λ (translateHex d.val u) ∈ P.support
      rw [quotientHex_translate_period d.property]
      exact hc (Set.mem_image_of_mem _ hu)
    have htrans {u u' : HexVertex} (hadj : honeycomb.Adj u u') :
        honeycomb.Adj (translateHex d.val u) (translateHex d.val u') := by
      have h := (honeycomb_adj_gridTriangleTranslate 1 d.val u u').mpr hadj
      have hunit (z : HexVertex) : gridTriangleTranslate 1 d.val z = translateHex d.val z := by
        rcases z with ⟨p, color⟩
        simp [gridTriangleTranslate, translateHex, Prod.add_def]
      rwa [hunit, hunit] at h
    have reach {u : HexVertex} (path : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ honeycomb.Adj a b) v u) :
        translateHex d.val u ∈ P.liftComponent root := by
      induction path with
      | refl => rwa [hshift]
      | tail _ hstep ih =>
        obtain ⟨hp, hr⟩ := ih
        have hadj : (honeycomb.induce P.liftSupport).Adj ⟨_, hp⟩ ⟨_, hmem hstep.2.1⟩ :=
          htrans hstep.2.2
        exact ⟨_, hr.trans hadj.reachable⟩
    exact ⟨d, fun _ ⟨u, hu, he⟩ => he ▸ reach (hpaths v hv u hu)⟩

end TiltedIsing.Impl.RG
