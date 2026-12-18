-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitIndex
public import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import all TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Distances inside the lifted endpoint supports and contraction trees -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

private theorem vacuumTree_distance_eq (x y : HexCoord) :
    dist (jetShellSite x) (jetShellSite y) = momentumNorm (rgIntegerDisplacement (x-y)) := by
  simp [dist_eq_norm, jetShellSite, Complex.norm_def, Complex.normSq_apply,
    momentumNorm, rgIntegerDisplacement, Int.cast_sub, pow_two]

/-- Internal honeycomb tree edges of a regular patch already use the
shortest representatives when the systole exceeds twice the edge length
unit. The selected contraction lines use shortest representatives
independently of this size condition. -/
theorem vacuumInputConnectingTree_shortestShift_eq_zero (T : RGTorusShape)
    (hT : 2 < vacuumTreeSystole T) (P : TorusFirstTreesPlanarInput)
    {x y : ↥(P.support : Set HexVertex)} (hxy : (vacuumInputConnectingTree P).Adj x y) :
    vacuumTreeShortestShift (rgPeriodLattice T.basis) (x.val.1 - y.val.1) = 0 := by
  have h := regularCharts_step_norm_le_one ((vacuumInputConnectingTree_spec P).1 hxy)
  rw [← dist_eq_norm, vacuumTree_distance_eq] at h
  change momentumNorm (rgIntegerDisplacement (x.val.1 - y.val.1)) ≤ 1 at h
  refine vacuumTreeShortestShift_eq_of_short T _ 0 ?_
  simp only [AddSubgroup.coe_zero, add_zero]
  linarith

private noncomputable def vacuumEndpointEdgeLength (P : TorusFirstTreesPlanarInput) :
    Sym2 ↥(P.support : Set HexVertex) → ℝ :=
  Sym2.lift ⟨fun x y => dist (jetShellSite x.val.1) (jetShellSite y.val.1),
    fun x y => dist_comm (jetShellSite x.val.1) (jetShellSite y.val.1)⟩

private theorem vacuumEndpointWalk_dist_le (P : TorusFirstTreesPlanarInput)
    {x y : ↥(P.support : Set HexVertex)} (w : (vacuumInputConnectingTree P).Walk x y) :
    dist (jetShellSite x.val.1) (jetShellSite y.val.1) ≤
      (w.edges.map (vacuumEndpointEdgeLength P)).sum := by
  induction w with
  | nil => simp
  | @cons x z y h p ih =>
    change dist (jetShellSite x.val.1) (jetShellSite y.val.1) ≤
      dist (jetShellSite x.val.1) (jetShellSite z.val.1) + (p.edges.map (vacuumEndpointEdgeLength P)).sum
    exact (dist_triangle (jetShellSite x.val.1) (jetShellSite z.val.1) (jetShellSite y.val.1)).trans
      (add_le_add_right ih _)

/-- The internal tree bounds the Euclidean distance between any two
vertices of the endpoint, including its incident source positions. -/
theorem vacuumInputConnectingLength_dist_le (P : TorusFirstTreesPlanarInput)
    (x y : ↥(P.support : Set HexVertex)) :
    dist (jetShellSite x.val.1) (jetShellSite y.val.1) ≤ vacuumInputConnectingLength P := by
  let G := vacuumInputConnectingTree P
  obtain ⟨w,hw,_⟩ := (vacuumInputConnectingTree_spec P).2.existsUnique_path x y
  refine (vacuumEndpointWalk_dist_le P w).trans ?_
  rw [← List.sum_toFinset (vacuumEndpointEdgeLength P) hw.isTrail.edges_nodup]
  have hsub : w.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hn (e : Sym2 ↥(P.support : Set HexVertex)) : 0 ≤ vacuumEndpointEdgeLength P e := by
    induction e using Sym2.inductionOn with
    | hf a b => exact dist_nonneg (x := jetShellSite a.val.1) (y := jetShellSite b.val.1)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hn e)).trans_eq ?_
  unfold vacuumInputConnectingLength
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.inductionOn
  exact vacuumTree_distance_eq _ _

private theorem vacuumTreeCluster_diam_fin {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (S : Fin (n+1) → Set X) (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val)
    (a b : Fin n → X) (ha : ∀ i, a i ∈ S (p i)) (hb : ∀ i, b i ∈ S i.succ) :
    Metric.diam (⋃ i, S i) ≤ (∑ i, Metric.diam (S i)) + ∑ i, dist (a i) (b i) := by
  induction n with
  | zero =>
    have hu : (⋃ i : Fin 1, S i) = S 0 := by
      ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => (Subsingleton.elim i 0) ▸ hi, fun hi => ⟨0, hi⟩⟩
    simp [hu]
  | succ n ih =>
    let S' : Fin (n+1) → Set X := fun i => S i.castSucc
    let p' : Fin n → Fin (n+1) := fun i =>
      ⟨(p i.castSucc).val, by have h := hp i.castSucc; simp only [Fin.val_castSucc] at h; omega⟩
    have ha' (i : Fin n) : a i.castSucc ∈ S' (p' i) := ha i.castSucc
    have hb' (i : Fin n) : b i.castSucc ∈ S' i.succ := by
      simpa only [S', Fin.succ_castSucc] using hb i.castSucc
    have hi := ih S' p' (fun i => hp i.castSucc) (fun i => a i.castSucc) (fun i => b i.castSucc) ha' hb'
    let j : Fin (n+1) := ⟨(p (Fin.last n)).val, by
      have h := hp (Fin.last n)
      simp only [Fin.val_last] at h
      omega⟩
    have hm : a (Fin.last n) ∈ ⋃ i, S' i := Set.mem_iUnion.mpr ⟨j, ha (Fin.last n)⟩
    have hlast : b (Fin.last n) ∈ S (Fin.last (n+1)) := by simpa using hb (Fin.last n)
    have hu : (⋃ i, S i) = (⋃ i, S' i) ∪ S (Fin.last (n+1)) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hz⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hz
        | cast i => exact Or.inl ⟨i, hz⟩
      · rintro (⟨i, hz⟩ | hz)
        · exact ⟨i.castSucc, hz⟩
        · exact ⟨Fin.last _, hz⟩
    rw [hu]
    apply (Metric.diam_union hm hlast).trans
    rw [Fin.sum_univ_castSucc (fun i => Metric.diam (S i)),
      Fin.sum_univ_castSucc (fun i => dist (a i) (b i))]
    dsimp only [S'] at hi
    linarith only [hi]

/-- Join the complete endpoint supports in a rooted tree. The full
diameter is at most the sum of all internal lengths and selected line
lengths. Each parent line and each endpoint contributes once. -/
theorem vacuumTreeCluster_diam_le {X : Type*} [PseudoMetricSpace X]
    {r : ℕ} (G : SimpleGraph (Fin (r+1))) (hc : G.Connected) (root : Fin (r+1))
    (S : Fin (r+1) → Set X) (a b : {v : Fin (r+1) // v ≠ root} → X)
    (ha : ∀ v, a v ∈ S (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, b v ∈ S v.val) :
    Metric.diam (⋃ i, S i) ≤ (∑ i, Metric.diam (S i)) + ∑ i, dist (a i) (b i) := by
  obtain ⟨e, he, hp⟩ := jetKernelOneStep_tree_order G hc root
  let ev := jetKernelOneStepNonrootEquiv e root he
  let parent : Fin r → Fin (r+1) := fun i => e.symm (renormalizedAnchorParent G hc root (ev i))
  have hparent (i : Fin r) : (parent i).val ≤ i.val := by
    have h := hp (ev i)
    change (parent i).val < (e.symm (e i.succ)).val at h
    simpa only [e.symm_apply_apply, Fin.val_succ, Nat.lt_add_one_iff] using h
  have hpa (i : Fin r) : a (ev i) ∈ S (e (parent i)) := by
    simpa only [parent, e.apply_symm_apply] using ha (ev i)
  have hpb (i : Fin r) : b (ev i) ∈ S (e i.succ) := hb (ev i)
  have h := vacuumTreeCluster_diam_fin r (fun i => S (e i)) parent hparent
    (fun i => a (ev i)) (fun i => b (ev i)) hpa hpb
  rw [e.surjective.iUnion_comp S, e.sum_comp (fun i => Metric.diam (S i)),
    ev.sum_comp (fun i => dist (a i) (b i))] at h
  exact h

/-- All lifted endpoint points, including the vertices of source incidences. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.liftedSupport
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT) : Set ℂ :=
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  ⋃ v, Set.range (fun z : ↥((R.endpoint v).support : Set HexVertex) =>
    jetShellSite (z.val.1 + (u.val.1 v).val))

/-- The short common tree lies within one plane neighborhood. This
uses the actual selected line slots and the whole endpoint supports. -/
theorem VacuumRegularAllocatedHistory.diam_liftedSupport_le_treeLength
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT) :
    Metric.diam (a.liftedSupport hT u) ≤ a.treeLength hT u := by
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let i := a.outer
  let P := R.endpoint
  let word := physicalTorusOuterWords i.1
  let slots := firstTreeInputSlotLabel word
  let slot := firstTreeInputSlotEnum word
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let S := i.2.2.1.val
  let hist := i.2.2.2.1.val
  let x := vacuumRegularReferenceSlot a R
  let b (l : a.Line) := jetKernelOneStepHistoryBlackEmbedding hist l
  let w (l : a.Line) := jetKernelOneStepHistoryWhiteEmbedding hist l
  let bl (l : a.Line) := f.blackVertex (b l)
  let wh (l : a.Line) := f.whiteVertex (w l)
  let Y (v : Fin (k+1)) := Set.range (fun z : ↥((P v).support : Set HexVertex) =>
    jetShellSite (z.val.1 + (u.val.1 v).val))
  let yb (l : a.Line) := jetShellSite (x (bs (b l)) + (u.val.1 (bl l)).val)
  let yw (l : a.Line) := jetShellSite (x (ws (w l)) + (u.val.1 (wh l)).val)
  have hx (j : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (x j, decide ((slots j).2 = 0)) ∈ (P (slot j).1).support := by
    have hh := ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i P R.embedded R.projects).choose_spec 0).1 j
    have hz (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
      rw [lastModeUVTranslateInput_support]
      have ht : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
      rw [ht, Finset.image_id]
    change (x j, decide ((slots j).2 = 0)) ∈ ((P (slot j).1).support : Set HexVertex)
    simpa only [Pi.zero_apply, AddSubgroup.coe_zero, add_zero, hz, x,
      vacuumRegularReferenceSlot] using hh.2
  have hb (l : a.Line) : yb l ∈ Y (bl l) := by
    have hb' : (slot (bs (b l))).1 = bl l := rfl
    refine ⟨⟨(x (bs (b l)), decide ((slots (bs (b l))).2 = 0)), ?_⟩, rfl⟩
    rw [← hb']
    exact hx _
  have hw (l : a.Line) : yw l ∈ Y (wh l) := by
    have hw' : (slot (ws (w l))).1 = wh l := rfl
    refine ⟨⟨(x (ws (w l)), decide ((slots (ws (w l))).2 = 0)), ?_⟩, rfl⟩
    rw [← hw']
    exact hx _
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (k+1)) => e.1.1) (fun e => e.1.2) S
  let hG := (wickSpanningTrees_isTree i.2.2.1.property).connected
  let root := a.1 0
  let J := {v : Fin (k+1) // v ≠ root}
  let line := jetKernelOneStepParentLineIndex S i.2.2.1.property root
  let A (v : J) := if bl (line v) = v.val then yw (line v) else yb (line v)
  let B (v : J) := if bl (line v) = v.val then yb (line v) else yw (line v)
  have he (v : J) :
      (bl (line v) = v.val ∧ wh (line v) = renormalizedAnchorParent G hG root v) ∨
      (bl (line v) = renormalizedAnchorParent G hG root v ∧ wh (line v) = v.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S i.2.2.1.property
      root f.blackVertex f.whiteVertex i.2.2.2.1 v)
  have hAB (v : J) : A v ∈ Y (renormalizedAnchorParent G hG root v) ∧ B v ∈ Y v.val := by
    rcases he v with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simpa only [A, B, ite_eq_left hl, hl, hr] using And.intro (hw (line v)) (hb (line v))
    · have hn : bl (line v) ≠ v.val :=
        hl ▸ (renormalizedAnchorParent_adj G hG root v).ne.symm
      simpa only [A, B, ite_eq_right hn, hl, hr] using And.intro (hb (line v)) (hw (line v))
  have hdist (v : J) : dist (A v) (B v) = dist (yb (line v)) (yw (line v)) := by
    unfold A B
    split_ifs
    · exact dist_comm _ _
    · rfl
  have hline (l : a.Line) : dist (yb l) (yw l) = a.selectedLength hT u l := by
    have hc : ContractionHistoryCompatible S.toList f.blackVertex f.whiteVertex hist :=
      (Finset.mem_filter.mp i.2.2.2.1.property).2
    have hends (l : a.Line) : s(bl l, wh l) = s((S.toList.get l).1.1, (S.toList.get l).1.2) :=
      contractionHistoryCompatible_get S.toList f.blackVertex f.whiteVertex hist hc l
    have hs : a.lineLiftEquiv hT u l = u.val.1 (bl l) - u.val.1 (wh l) :=
      vacuumSourceLifts_equiv_apply (Γ := rgPeriodLattice T.basis) S i.2.2.1.property bl wh hends a.1
        (fun l => ⟨(R.source l).1 - (e l).val.1, (R.aligned l).2⟩) u l
    unfold yb yw
    rw [vacuumTree_distance_eq, VacuumRegularAllocatedHistory.selectedLength, hs]
    apply congrArg (fun z => momentumNorm (rgIntegerDisplacement z))
    change _ = x (bs (b l)) - x (ws (w l)) + ((u.val.1 (bl l)).val - (u.val.1 (wh l)).val)
    abel
  have hY (v : Fin (k+1)) : Metric.diam (Y v) ≤ vacuumInputConnectingLength (P v) := by
    apply Metric.diam_le_of_forall_dist_le (vacuumInputConnectingLength_nonneg _)
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    have hl := vacuumInputConnectingLength_dist_le (P v) z w
    rw [vacuumTree_distance_eq] at hl ⊢
    rwa [add_sub_add_right_eq_sub]
  have h := vacuumTreeCluster_diam_le G hG root Y A B (fun v => (hAB v).1) (fun v => (hAB v).2)
  simp_rw [hdist, hline] at h
  have hsum : (∑ v : J, a.selectedLength hT u (line v)) = ∑ l : a.Line, a.selectedLength hT u l :=
    (jetKernelOneStepParentLineIndex S i.2.2.1.property root).sum_comp _
  rw [hsum] at h
  exact h.trans (add_le_add_left (Finset.sum_le_sum (fun v _ => hY v)) _)

/-- An original fast or retained slot belongs to the full lifted tree
support. The owner is read from the original endpoint word. -/
theorem VacuumRegularAllocatedHistory.liftedSlot_mem
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    ∀ j : Fin (Fintype.card (FirstTreeInputSlot word)),
      jetShellSite (x j + (u.val.1 (slot j).1).val) ∈ a.liftedSupport hT u := by
  intro i word slot x j
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let P := R.endpoint
  let l := (slot j).1
  let z := (x j, decide ((firstTreeInputSlotLabel word j).2 = 0))
  have hh := ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    i P R.embedded R.projects).choose_spec 0).1 j
  have hz (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
    rw [lastModeUVTranslateInput_support]
    have ht : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
    rw [ht, Finset.image_id]
  have hmem : z ∈ (P l).support := by
    change z ∈ ((P l).support : Set HexVertex)
    simpa only [z, x, l, vacuumRegularReferenceSlot, Pi.zero_apply, AddSubgroup.coe_zero, add_zero, hz]
      using hh.2
  exact Set.mem_iUnion.mpr ⟨l, ⟨⟨z,hmem⟩, rfl⟩⟩

/-- Any two positions of the short common lift are strictly within a
quarter period. The reflected covariance coordinates preserve this
Euclidean distance. -/
theorem VacuumRegularAllocatedHistory.shortLift_pair_lt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT)
    (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    (p q : HexCoord) (hp : jetShellSite p ∈ a.liftedSupport hT u)
    (hq : jetShellSite q ∈ a.liftedSupport hT u) :
    let z := torusFirstStepModeCoordinates p - torusFirstStepModeCoordinates q
    momentumNorm (z.1, z.2) < vacuumTreeSystole T / 4 := by
  have hb : Bornology.IsBounded (a.liftedSupport hT u) :=
    (Set.finite_iUnion (fun _ => Set.finite_range _)).isBounded
  have hd := (Metric.dist_le_diam_of_mem hb hp hq).trans (a.diam_liftedSupport_le_treeLength hT u)
  rw [vacuumTree_distance_eq] at hd
  have he : momentumNorm (rgIntegerDisplacement (p-q)) =
      momentumNorm ((torusFirstStepModeCoordinates p - torusFirstStepModeCoordinates q).1,
        (torusFirstStepModeCoordinates p - torusFirstStepModeCoordinates q).2) := by
    unfold momentumNorm
    congr 1
    simp only [torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
    ring
  exact (he ▸ hd).trans_lt hu

end TiltedIsing.Impl.RG.Packet3

