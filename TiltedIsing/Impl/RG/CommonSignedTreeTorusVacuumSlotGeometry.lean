-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularFibre
public import TiltedIsing.Impl.RG.TorusFirstStepImageSourceWord
import TiltedIsing.Impl.RG.TorusFirstStepImageSourceWord
import Mathlib.Tactic

/-! # Translation of every original occurrence of regular vacuum inputs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

private theorem translatedInput_edges (d : HexCoord) (p : TorusFirstTreesPlanarInput) :
    (lastModeUVTranslateInput d p).edges = p.edges.image (rgTranslatePlanarEdge d) := by
  cases p with
  | inl P => exact firstBulkTranslatePattern_edges d P
  | inr e => exact (Finset.image_singleton _ _).symm

private theorem regularEndpoint_exists_orderedEdges
    (T : RGTorusShape) {J : Finset (RGTorusEdgeOrbit T)} (q : TorusFirstTreesInput T J)
    (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hp : q.map id Subtype.val = P.project T hi) :
    ∃ U : List (HexVertex × HexVertex), U.Perm P.edges.toList ∧
      U.map (rgPlanarEdgeOrbit T) = (torusFirstTreesInputPattern q).val.toList := by
  let S := (torusFirstTreesInputPattern q).val
  have hS : P.edges.image (rgPlanarEdgeOrbit T) = S := by
    have h := congrArg (fun i : RGTorusPattern T ⊕ RGTorusEdgeOrbit T =>
      (i.elim id torusFirstTreesFreeSourcePattern).val) hp
    have hleft : (q.map id Subtype.val).elim id torusFirstTreesFreeSourcePattern = torusFirstTreesInputPattern q := by
      cases q <;> rfl
    have hright : ((P.project T hi).elim id torusFirstTreesFreeSourcePattern).val =
        P.edges.image (rgPlanarEdgeOrbit T) := by
      cases P <;> rfl
    rw [hright, hleft] at h
    exact h.symm
  let toOrbit (e : P.edges) : S :=
    ⟨rgPlanarEdgeOrbit T e.val,hS ▸ Finset.mem_image_of_mem _ e.property⟩
  let l := S.toList
  have hBij : Function.Bijective toOrbit := by
    constructor
    · intro a b h
      have ha := P.edges_spec a.property
      have hb := P.edges_spec b.property
      have hEnds := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T ha.1 hb.1 ha.2.1 hb.2.1
        (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (hi ha.2.2.1 hb.2.2.1 hEnds.1) (hi ha.2.2.2 hb.2.2.2 hEnds.2))
    · intro e
      have hm : e.val ∈ P.edges.image (rgPlanarEdgeOrbit T) := by rw [hS]; exact e.property
      obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hm
      exact ⟨⟨a,ha⟩,Subtype.ext h⟩
  let E := Equiv.ofBijective toOrbit hBij
  let fromOrbit (e : {e // e ∈ l}) := (E.symm ⟨e.val, Finset.mem_toList.mp e.property⟩).val
  let U := l.attach.map fromOrbit
  have hU : U.map (rgPlanarEdgeOrbit T) = l := by
    rw [show U = l.attach.map fromOrbit from rfl, List.map_map]
    have hr (v : {e // e ∈ l}) : rgPlanarEdgeOrbit T (fromOrbit v) = v.val :=
      congrArg Subtype.val (E.apply_symm_apply ⟨v.val,Finset.mem_toList.mp v.property⟩)
    simp only [Function.comp_def, hr, List.attach_map_subtype_val]
  have hn : U.Nodup := ((hU.symm ▸ Finset.nodup_toList S) : (U.map (rgPlanarEdgeOrbit T)).Nodup).of_map _
  refine ⟨U, (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr ?_,hU⟩
  intro a
  rw [Finset.mem_toList]
  constructor
  · rintro ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact (E.symm ⟨v.val,Finset.mem_toList.mp v.property⟩).property
  · intro ha
    let v : {v // v ∈ l} := ⟨(E ⟨a,ha⟩).val,Finset.mem_toList.mpr (E ⟨a,ha⟩).property⟩
    exact List.mem_map.mpr ⟨v,List.mem_attach _ _,congrArg Subtype.val (E.symm_apply_apply ⟨a,ha⟩)⟩

/-- One choice of lifted occurrence positions works simultaneously for all
independent endpoint shifts. The original selected-line and residual
indices can therefore be used unchanged. Membership in the actual
translated endpoint is retained for the path estimate. -/
theorem physicalVacuumHistory_exists_translatableSlotLift
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (i : PhysicalTorusOuterHistory J k n) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v)) :
    let Γ := rgPeriodLattice T.basis
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
      ∀ d : Fin k → Γ,
        let p (v : Fin k) := lastModeUVTranslateInput (d v).val (P v)
        let x' (j : Fin (Fintype.card (FirstTreeInputSlot word))) := x j + (d (slot j).1).val
        (∀ j, (x' j : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label j).1 ∧
          (x' j, decide ((label j).2 = 0)) ∈ ((p (slot j).1).support : Set HexVertex)) ∧
        (∏ j, if (label j).2 = 0 then torusFirstTreesBlackSiteGauge y (x' j)
          else torusFirstTreesWhiteSiteGauge y (x' j)) =
          ∏ v, ∏ e ∈ (p v).edges, torusFirstTreesBlackSiteGauge y e.1.1 *
            torusFirstTreesWhiteSiteGauge y e.2.1 := by
  intro Γ word slot label
  have hL (v : Fin k) := regularEndpoint_exists_orderedEdges T (i.1 v) (P v) (hi v) (hp v)
  choose U hPerm hProj using hL
  let V (v : Fin k) := (U v).flatMap (fun e => [e.1,e.2])
  let L := torusFirstStepImageTorusLabel T ∘ quotientHex Γ
  have hV (v : Fin k) : (V v).map L = word v := by
    unfold V word physicalTorusOuterWords torusFirstTreesPatternWord
    rw [← hProj v, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro e he
    have hs := (P v).edges_spec (Finset.mem_toList.mp ((hPerm v).mem_iff.mp he))
    simpa only [List.map_cons, List.map_nil, L, Function.comp_def] using
      (torusFirstStep_planarEdgeOrbit_word T e hs.1 hs.2.1).symm
  have hlen (v : Fin k) : (V v).length = (word v).length := by rw [← hV v, List.length_map]
  let w (z : FirstTreeInputSlot word) := (V z.1).get (Fin.cast (hlen z.1).symm z.2)
  let x (j : Fin (Fintype.card (FirstTreeInputSlot word))) := (w (slot j)).1
  have hLabel (j : Fin (Fintype.card (FirstTreeInputSlot word))) : L (w (slot j)) = label j := by
    let z := slot j
    change L ((V z.1).get (Fin.cast (hlen z.1).symm z.2)) = (word z.1).get z.2
    have hh := List.ext_get_iff.mp (hV z.1)
    have hj : z.2.val < (V z.1).length := by rw [hlen]; exact z.2.isLt
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using
      hh.2 z.2.val (by rw [List.length_map]; exact hj) z.2.isLt
  let gauge (a : HexVertex) := if a.2 then torusFirstTreesBlackSiteGauge y a.1
    else torusFirstTreesWhiteSiteGauge y a.1
  refine ⟨x,?_⟩
  intro d p x'
  let t (v : Fin k) := translateHex (d v).val
  have hColor (j : Fin (Fintype.card (FirstTreeInputSlot word))) :
      decide ((label j).2 = 0) = (w (slot j)).2 := by
    rw [← hLabel j]
    cases h : (w (slot j)).2 <;> simp [L, torusFirstStepImageTorusLabel, quotientHex, h]
  have hpos (j : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (x j : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label j).1 := by
    rw [← hLabel j]
    change ((w (slot j)).1 : HexCoord ⧸ Γ) =
      rgBerezinCoordinateIndex T ((rgBerezinCoordinateIndex T).symm
        ((w (slot j)).1 : HexCoord ⧸ Γ))
    rw [Equiv.apply_symm_apply]
  have hmem (z : FirstTreeInputSlot word) : w z ∈ (P z.1).support := by
    have hv : w z ∈ V z.1 := List.get_mem _ _
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
    have hs := (P z.1).edges_spec (Finset.mem_toList.mp ((hPerm z.1).mem_iff.mp ha))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.elim (fun h => h.symm ▸ hs.2.2.1) (fun h => h.symm ▸ hs.2.2.2)
  refine ⟨fun j => ⟨?_,?_⟩,?_⟩
  · rw [← hpos j]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by
      change x j + (d (slot j).1).val - x j ∈ Γ
      simp [(d (slot j).1).property])
  · rw [hColor j]
    change t (slot j).1 (w (slot j)) ∈ (p (slot j).1).support
    rw [lastModeUVTranslateInput_support]
    exact Finset.mem_image_of_mem _ (hmem _)
  · have hGauge (j : Fin (Fintype.card (FirstTreeInputSlot word))) :
        (if (label j).2 = 0 then torusFirstTreesBlackSiteGauge y (x' j)
          else torusFirstTreesWhiteSiteGauge y (x' j)) = gauge (t (slot j).1 (w (slot j))) := by
      have hc : ((label j).2 = 0) ↔ (w (slot j)).2 = true := by
        rw [← hColor j, decide_eq_true_eq]
      simp only [gauge, t, translateHex, hc, x', x]
    simp_rw [hGauge]
    change (∏ j, (fun z => gauge (t z.1 (w z))) (slot j)) = _
    rw [slot.prod_comp (fun z => gauge (t z.1 (w z))), Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro v _
    change (∏ j : Fin (word v).length, (gauge ∘ t v ∘ (V v).get)
      (finCongr (hlen v).symm j)) = _
    rw [(finCongr (hlen v).symm).prod_comp (gauge ∘ t v ∘ (V v).get)]
    have hg : ((V v).map (gauge ∘ t v)).prod =
        ∏ e ∈ (p v).edges, torusFirstTreesBlackSiteGauge y e.1.1 * torusFirstTreesWhiteSiteGauge y e.2.1 := by
      unfold V
      rw [torusFirstStep_flatMap_pair_prod (U v) Prod.fst Prod.snd (gauge ∘ t v)]
      let g (e : HexVertex × HexVertex) :=
        torusFirstTreesBlackSiteGauge y e.1.1 * torusFirstTreesWhiteSiteGauge y e.2.1
      have hr (a : HexVertex × HexVertex) (ha : a ∈ U v) :
          (gauge ∘ t v) a.1 * (gauge ∘ t v) a.2 = g (rgTranslatePlanarEdge (d v).val a) := by
        have hs := (P v).edges_spec (Finset.mem_toList.mp ((hPerm v).mem_iff.mp ha))
        have hw : a.2.2 = false := by
          rcases hs.1 with h | h
          · exact h.2.1
          · exact False.elim (Bool.false_ne_true (h.2.1.symm.trans hs.2.1))
        simp [g, t, gauge, translateHex, rgTranslatePlanarEdge, hs.2.1, hw]
      rw [List.map_congr_left hr]
      change ((U v).map (g ∘ rgTranslatePlanarEdge (d v).val)).prod = ∏ e ∈ (p v).edges, g e
      have hinj : Set.InjOn (rgTranslatePlanarEdge (d v).val) ((P v).edges : Set (HexVertex × HexVertex)) := by
        intro a _ b _ h
        simp only [rgTranslatePlanarEdge, translateHex, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext (add_right_cancel h.1.1) h.1.2)
          (Prod.ext (add_right_cancel h.2.1) h.2.2)
      rw [((hPerm v).map (g ∘ rgTranslatePlanarEdge (d v).val)).prod_eq,
        Finset.prod_map_toList, translatedInput_edges, Finset.prod_image hinj]
      rfl
    rw [← List.ofFn_getElem_eq_map (V v) (gauge ∘ t v), List.prod_ofFn] at hg
    exact hg

end TiltedIsing.Impl.RG.Packet3

