-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusEnlargedAtomTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFinalGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientAgreement
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowConfigurations
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCommonWindow

/-! # Exact final overlap groups in translated lift-first torus windows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)

local notation "Λ" => diagonalLattice n a b
local notation "S" => interfaceMatchingSectorOf n a b hn M
local notation "s" => U.sectorEquiv.symm S
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "i" => auxiliaryLiftFirstWindowObjectEmbedding U hn M P root
/-- Rebase the chosen physical sector’s tiles into the actual window coordinates. -/
abbrev auxiliaryLiftFirstNativeTileRebase :
    PeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ ↪ PeriodicTile n a b :=
  (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S)).toEmbedding

/-- A valid raw group of the actual torus window gas. -/
abbrev AuxiliaryLiftFirstNativeWindowGroup (t : ℝ) :=
  {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}

/-- Read the raw configuration's tile pattern in the matching's native torus coordinates. -/
def auxiliaryLiftFirstNativeWindowBase (t : ℝ) (g : AuxiliaryLiftFirstNativeWindowGroup U hn M P root t) :
    Finset (PeriodicTile n a b) :=
  (auxiliaryLiftFirstGasPatternTiles U s t (g.val.embDomain (i t))).map (auxiliaryLiftFirstNativeTileRebase U hn M)

/-- Read the complete enlarged tile pattern in the matching's native torus coordinates. -/
def auxiliaryLiftFirstNativeWindowEnlarged (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : AuxiliaryLiftFirstNativeWindowGroup U hn M P root t) : Finset (PeriodicTile n a b) :=
  (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR (g.val.embDomain (i t))).map (auxiliaryLiftFirstNativeTileRebase U hn M)

/-- One final overlap group with exact enlarged union `W`, using the actual torus window gas. -/
abbrev AuxiliaryLiftFirstNativeWindowSummand (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset (PeriodicTile n a b)) :=
  let win := auxiliaryLiftFirstNativeWindowEnlarged U hn M P root t β L hL R hR
  let A := {g : AuxiliaryLiftFirstNativeWindowGroup U hn M P root t // win g ⊆ W}
  SummandFiber (fun g : A => auxiliaryLiftFirstNativeWindowBase U hn M P root t g.val)
    (fun g : A => win g.val) W

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translate a single final overlap-connected group with exact enlarged
-- union W. All constituent weights, with their original multiplicities, agree.
theorem auxiliaryLiftFirst_torusWindowFinalGroups_translate (v : HexCoord)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow v P).liftSupport)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset (PeriodicTile n a b)) :
    let N := auxiliaryLiftFirstTranslateTorusMatching v M
    let Q := auxiliaryLiftFirstTranslateTorusWindow v P
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root'
    ∃ E : AuxiliaryLiftFirstNativeWindowSummand U hn M P root t β L hL R hR W ≃
        AuxiliaryLiftFirstNativeWindowSummand U hn N Q root' t β L hL R hR (canonicalPatternTranslation v W),
      ∀ g, (∏ x ∈ (E g).val, (H t).weight x.val.val) = ∏ x ∈ g.val, (G t).weight x.val.val := by
  intro N Q H
  let e := canonicalTileTranslation n a b v
  let b₀ := auxiliaryLiftFirstNativeWindowBase U hn M P root t
  let b₁ := auxiliaryLiftFirstNativeWindowBase U hn N Q root' t
  let w₀ := auxiliaryLiftFirstNativeWindowEnlarged U hn M P root t β L hL R hR
  let w₁ := auxiliaryLiftFirstNativeWindowEnlarged U hn N Q root' t β L hL R hR
  obtain ⟨F, hF⟩ :=
    auxiliaryLiftFirst_torusWindowEnlargedAtoms_translate U hn v M P root hP root' t β L hL R hR
  have hb (g) : b₁ (F g) = (b₀ g).map e.toEmbedding := (hF g).2.1
  have hw (g) : w₁ (F g) = (w₀ g).map e.toEmbedding := (hF g).2.2
  let A := {g // w₀ g ⊆ W}
  let B := {g // w₁ g ⊆ canonicalPatternTranslation v W}
  let L₀ : A ≃ B := F.subtypeEquiv (fun g => by
    change w₀ g ⊆ W ↔ w₁ (F g) ⊆ W.map e.toEmbedding
    rw [hw g, Finset.map_subset_map])
  let base (g : A) := b₀ g.val
  let win (g : A) := w₀ g.val
  let base' (g : B) := b₁ g.val
  let win' (g : B) := w₁ g.val
  have hbaseSub (g : A) : base g ⊆ W := by
    change (auxiliaryLiftFirstGasPatternTiles U s t (g.val.val.embDomain (i t))).map (auxiliaryLiftFirstNativeTileRebase U hn M) ⊆ W
    exact (Finset.map_subset_map.mpr (auxiliaryLiftFirstGasPatternTiles_subset_enlarged
      U s t β L hL R hR (g.val.val.embDomain (i t)))).trans g.property
  have readBase (g : A) : base' (L₀ g) = (base g).image e :=
    (hb g.val).trans (Finset.map_eq_image _ _)
  have readWin (g : A) : win' (L₀ g) = (win g).image e :=
    (hw g.val).trans (Finset.map_eq_image _ _)
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_summandFiber_equiv_on_window L₀ e W e.injective.injOn
      base win base' win' hbaseSub Subtype.property readBase readWin
  have htarget : W.image e = canonicalPatternTranslation v W :=
    (Finset.map_eq_image e.toEmbedding W).symm
  let castFiber := Equiv.cast (congrArg (SummandFiber base' win') htarget)
  have preserve {X Y : Finset (PeriodicTile n a b)} (h : X = Y) (z : SummandFiber base' win' X) :
      (Equiv.cast (congrArg (SummandFiber base' win') h) z).val = z.val := by
    subst Y
    rfl
  refine ⟨E.trans castFiber, fun g => ?_⟩
  change (∏ x ∈ (castFiber (E g)).val, (H t).weight x.val.val) = _
  rw [preserve htarget, hE g, Finset.prod_map]
  exact Finset.prod_congr rfl (fun x _ => (hF x.val).1)

private theorem referenceWindow_rebase_support {X Y : InterfaceMatchingSector} (h : X = Y)
    (P : TorusPartialMatching (diagonalLattice Y.n Y.Θ₁ Y.Θ₂))
    (W : Finset (PeriodicTile Y.n Y.Θ₁ Y.Θ₂))
    (hP : P.support = periodicPatternSupport Y.n Y.Θ₁ Y.Θ₂ W) :
    let Q := cast (congrArg (fun X₀ : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice X₀.n X₀.Θ₁ X₀.Θ₂)) h.symm) P
    Q.support = periodicPatternSupport X.n X.Θ₁ X.Θ₂
      (W.map (auxiliaryLiftFirstReferenceTileRebase h.symm).toEmbedding) := by
  subst Y
  change P.support = periodicPatternSupport X.n X.Θ₁ X.Θ₂ (W.map (Function.Embedding.refl _))
  rw [Finset.map_refl]
  exact hP

private theorem rebaseTileMap_inverse {X Y : InterfaceMatchingSector} (h : X = Y)
    (W : Finset (PeriodicTile Y.n Y.Θ₁ Y.Θ₂)) :
    (W.map (auxiliaryLiftFirstReferenceTileRebase h.symm).toEmbedding).map
        (auxiliaryLiftFirstReferenceTileRebase h).toEmbedding = W := by
  subst Y
  change (W.map (Function.Embedding.refl _)).map (Function.Embedding.refl _) = W
  rw [Finset.map_refl, Finset.map_refl]

/-- Every unrestricted summand with exact enlarged pattern `W` is represented
exactly once by its restriction to the matching window of `W`. -/
theorem auxiliaryLiftFirst_nativeWindowSummand_equiv_tileSummand
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (W : Finset (PeriodicTile n a b)) (hW : P.support = periodicPatternSupport n a b W) :
    let hS := U.sectorEquiv.apply_symm_apply S
    let W' := W.map (auxiliaryLiftFirstReferenceTileRebase hS.symm).toEmbedding
    ∃ E : AuxiliaryLiftFirstTileSummand U s t β L hL R hR W' ≃
        AuxiliaryLiftFirstNativeWindowSummand U hn M P root t β L hL R hR W,
      ∀ g, (∏ x ∈ (E g).val, (G t).weight x.val.val) =
        auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR W' g := by
  intro hS W'
  let K := auxiliaryLiftFirstNormalizedGasData U s t
  let X := U.sectorEquiv s
  let e := auxiliaryLiftFirstReferenceTileRebase hS
  have hW' : W'.map e.toEmbedding = W := rebaseTileMap_inverse hS W
  let base (g : {g : {c : K.Config // IsGroup K.ov c} // K.Valid g.val}) :=
    auxiliaryLiftFirstGasPatternTiles U s t g.val.val
  let win (g : {g : {c : K.Config // IsGroup K.ov c} // K.Valid g.val}) :=
    auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g.val.val
  let A := {g // win g ⊆ W'}
  let base' := auxiliaryLiftFirstNativeWindowBase U hn M P root t
  let win' := auxiliaryLiftFirstNativeWindowEnlarged U hn M P root t β L hL R hR
  let B := {g // win' g ⊆ W}
  have hinc (g : AuxiliaryLiftFirstNativeWindowGroup U hn M P root t) :=
    auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t g.val
  let ins (g : B) : A := by
    let c := g.val.val.embDomain (i t)
    refine ⟨⟨⟨c, (hinc g.val).2.2.2.mpr g.val.property.2⟩, (hinc g.val).1.mpr g.val.property.1⟩,
      ?_⟩
    have hg : (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR c).map e.toEmbedding ⊆ W := g.property
    rw [← hW'] at hg
    exact Finset.map_subset_map.mp hg
  have hinj : Function.Injective ins := by
    intro a b he
    have h : a.val.val.embDomain (i t) = b.val.val.embDomain (i t) :=
      congrArg (fun a : A => a.val.val.val) he
    exact Subtype.ext (Subtype.ext (Finsupp.embDomain_inj.mp h))
  have hsurj : Function.Surjective ins := by
    intro a
    let Q := cast (congrArg (fun X₀ : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice X₀.n X₀.Θ₁ X₀.Θ₂)) hS.symm) P
    have hQ : Q.support = periodicPatternSupport X.n X.Θ₁ X.Θ₂ W' :=
      referenceWindow_rebase_support hS P W hW
    have hb : base a.val ⊆ W' :=
      (auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s t β L hL R hR a.val.val.val).trans a.property
    have hsub : (periodicPatternSupport X.n X.Θ₁ X.Θ₂ (base a.val) : Set _) ⊆ Q.support := by
      rw [hQ]
      exact Lozenge.periodicPatternSupport_mono _ _ _ hb
    obtain ⟨g, hg, _⟩ := auxiliaryLiftFirstWindowConfiguration_exists U hn M P root t
      a.val.val.val a.val.property hP hsub
    have hc := auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t g
    let y : AuxiliaryLiftFirstNativeWindowGroup U hn M P root t :=
      ⟨g, hc.1.mp (hg.symm ▸ a.val.property), hc.2.2.2.mp (hg.symm ▸ a.val.val.property)⟩
    have hy : win' y ⊆ W := by
      change (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR (g.embDomain (i t))).map e.toEmbedding ⊆ W
      rw [hg, ← hW']
      exact Finset.map_subset_map.mpr a.property
    exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext (Subtype.ext hg))⟩
  let E : A ≃ B := (Equiv.ofBijective ins ⟨hinj, hsurj⟩).symm
  have hE (a : A) : (E a).val.val.embDomain (i t) = a.val.val.val :=
    congrArg (fun a : A => a.val.val.val) (E.symm_apply_apply a)
  have hb (a : A) : base a.val ⊆ W' :=
    (auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s t β L hL R hR a.val.val.val).trans a.property
  have hb' (a : A) : base' (E a).val = (base a.val).image e := by
    change (auxiliaryLiftFirstGasPatternTiles U s t ((E a).val.val.embDomain (i t))).map e.toEmbedding = _
    rw [hE]
    exact Finset.map_eq_image _ _
  have hw' (a : A) : win' (E a).val = (win a.val).image e := by
    change (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR ((E a).val.val.embDomain (i t))).map e.toEmbedding = _
    rw [hE]
    exact Finset.map_eq_image _ _
  have wt (a : A) : (G t).weight (E a).val.val = K.weight a.val.val.val := by
    rw [← hE a]
    exact (hinc (E a).val).2.2.1.symm
  exact auxiliaryLiftFirst_rebaseSummandFiber_of_window base win (base' ∘ Subtype.val)
    (win' ∘ Subtype.val) W' W e e.injective.injOn ((Finset.map_eq_image _ _).symm.trans hW')
    E hb hb' hw' (fun g => K.weight g.val.val) (fun g => (G t).weight g.val.val) wt

private theorem translatedWindow_exact_support (v : HexCoord)
    (W : Finset (PeriodicTile n a b)) (hW : P.support = periodicPatternSupport n a b W) :
    (auxiliaryLiftFirstTranslateTorusWindow v P).support =
      periodicPatternSupport n a b (canonicalPatternTranslation v W) := by
  let f : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation v
  let e := canonicalTileTranslation n a b v
  ext q
  obtain ⟨p, rfl⟩ := f.surjective q
  have hr : f p ∈ (auxiliaryLiftFirstTranslateTorusWindow v P).support ↔ p ∈ P.support :=
    auxiliaryLiftFirst_translatedWindow_support v P p
  rw [hr, hW, Finset.mem_coe, Finset.mem_coe, Lozenge.mem_periodicPatternSupport_iff,
    Lozenge.mem_periodicPatternSupport_iff]
  have read (x : PeriodicTile n a b) :
      f p ∈ periodicTileEdge n a b (e x) ↔ p ∈ periodicTileEdge n a b x := by
    rw [show periodicTileEdge n a b (e x) = Sym2.map f (periodicTileEdge n a b x)
      from canonicalTileTranslation_edge v x, Sym2.mem_map]
    exact ⟨fun ⟨y, hy, h⟩ => (f.injective h) ▸ hy, fun hp => ⟨p, hp, rfl⟩⟩
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨e x, Finset.mem_map_of_mem _ hx, ?_⟩
    simpa only [periodicTileEdge, Sym2.mem_iff] using
      (read x).mpr (by simpa only [periodicTileEdge, Sym2.mem_iff, e, Equiv.toEmbedding_apply] using h)
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    refine ⟨x, hx, ?_⟩
    simpa only [periodicTileEdge, Sym2.mem_iff] using
      (read x).mp (by simpa only [periodicTileEdge, Sym2.mem_iff, e, Equiv.toEmbedding_apply] using h)

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- On an active matching, translation reindexes every exact enlarged
-- final overlap group in its signed coefficient, including winding terms.
theorem auxiliaryLiftFirstCoefficientOnTorus_translate_of_active (v : HexCoord)
    (W : Finset (PeriodicTile n a b)) (hW : W ⊆ canonicalMatchingTiles M)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (hact : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    auxiliaryLiftFirstCoefficientOnTorus U hn (auxiliaryLiftFirstTranslateTorusMatching v M)
      t β L hL R hR (canonicalPatternTranslation v W) =
      auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR W := by
  let N := auxiliaryLiftFirstTranslateTorusMatching v M
  let S' := interfaceMatchingSectorOf n a b hn N
  let s' := U.sectorEquiv.symm S'
  let hS := U.sectorEquiv.apply_symm_apply S
  let hS' := U.sectorEquiv.apply_symm_apply S'
  let W₁ := canonicalPatternTranslation v W
  obtain ⟨P, hP, _, _⟩ := auxiliaryCommonWindow_partialMatching hn M M W hW hW
  let Q := auxiliaryLiftFirstTranslateTorusWindow v P
  have hconn : ((quotientHoneycomb Λ).induce P.support).Connected := hP.symm ▸ hc
  have hconn' : ((quotientHoneycomb Λ).induce Q.support).Connected :=
    auxiliaryLiftFirst_translatedWindow_connected v P hconn
  have hQ : Q.support = periodicPatternSupport n a b W₁ := translatedWindow_exact_support P v W hP
  obtain ⟨p₀⟩ := hconn.nonempty
  obtain ⟨p₁⟩ := hconn'.nonempty
  obtain ⟨r, hr⟩ := quotientHex_surjective Λ p₀.val
  obtain ⟨r', hr'⟩ := quotientHex_surjective Λ p₁.val
  let root : P.liftSupport := ⟨r, show quotientHex Λ r ∈ P.support from hr.symm ▸ p₀.property⟩
  let root' : Q.liftSupport := ⟨r', show quotientHex Λ r' ∈ Q.support from hr'.symm ▸ p₁.property⟩
  obtain ⟨A, hA⟩ := auxiliaryLiftFirst_nativeWindowSummand_equiv_tileSummand U hn M P root hconn t β L hL R hR W hP
  obtain ⟨B, hB⟩ := auxiliaryLiftFirst_nativeWindowSummand_equiv_tileSummand U hn N Q root' hconn' t β L hL R hR W₁ hQ
  obtain ⟨F, hF⟩ := auxiliaryLiftFirst_torusWindowFinalGroups_translate U hn M P root v hconn root' t β L hL R hR W
  let E := A.trans (F.trans B.symm)
  have hactive : AuxiliarySectorVerticalActive (U.sectorEquiv s') := by
    rw [hS']
    change 0 < lozengeCount n a b N 2
    rw [auxiliaryLiftFirst_lozengeCount_translate hn]
    rwa [hS] at hact
  unfold auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  rw [ite_eq_left hact, ite_eq_left hactive]
  change (∑' k, auxiliaryLiftFirstTileSummandWeight U s' t β L hL R hR
      (W₁.map (auxiliaryLiftFirstReferenceTileRebase hS'.symm).toEmbedding) k) =
    ∑' k, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR
      (W.map (auxiliaryLiftFirstReferenceTileRebase hS.symm).toEmbedding) k
  rw [← E.tsum_eq]
  apply tsum_congr
  intro k
  have k' := hB (B.symm (F (A k)))
  rw [B.apply_symm_apply] at k'
  exact k'.symm.trans ((hF (A k)).trans (hA k))

end
end TiltedIsing.Impl.RG
