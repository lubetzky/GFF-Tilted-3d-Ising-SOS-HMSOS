-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLift
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds

/-! # Diameter of the lifted field tree including its emitted positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- All lifted endpoint points, including the vertices of source incidences. -/
@[expose] noncomputable def PhysicalFieldRegularAllocatedHistory.liftedSupport
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT) : Set ℂ :=
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  ⋃ v, Set.range (fun z : ↥((R.endpoint v).support : Set HexVertex) =>
    jetShellSite (z.val.1 + (u.val.1 v).val))

/-- The diameter of a field tree controls the separations of all emitted slots. This
uses the actual selected line slots and the whole endpoint supports. -/
theorem PhysicalFieldRegularAllocatedHistory.diam_liftedSupport_le_treeLength
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT) :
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
  let x := a.referenceSlot hT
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
      PhysicalFieldRegularAllocatedHistory.referenceSlot] using hh.2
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
    rw [vacuumTree_distance_eq, PhysicalFieldRegularAllocatedHistory.selectedLength, hs]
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
theorem PhysicalFieldRegularAllocatedHistory.liftedSlot_mem
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT) :
    ∀ j : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))),
      jetShellSite (a.liftedSlot hT u j) ∈ a.liftedSupport hT u := by
  intro j
  let word := physicalTorusOuterWords a.outer.1
  let slot := firstTreeInputSlotEnum word
  let x := a.referenceSlot hT
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let P := R.endpoint
  let l := (slot j).1
  let z := (x j, decide ((firstTreeInputSlotLabel word j).2 = 0))
  have hh := ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    a.outer P R.embedded R.projects).choose_spec 0).1 j
  have hz (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
    rw [lastModeUVTranslateInput_support]
    have ht : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
    rw [ht, Finset.image_id]
  have hmem : z ∈ (P l).support := by
    change z ∈ ((P l).support : Set HexVertex)
    simpa only [z, x, l, PhysicalFieldRegularAllocatedHistory.referenceSlot, Pi.zero_apply, AddSubgroup.coe_zero, add_zero, hz]
      using hh.2
  exact Set.mem_iUnion.mpr ⟨l, ⟨⟨z,hmem⟩, rfl⟩⟩

/-- Any two positions of the short common lift are strictly within a
quarter period. The reflected covariance coordinates preserve this
Euclidean distance. -/
theorem PhysicalFieldRegularAllocatedHistory.shortLift_pair_lt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT)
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

/-- The spatial reserve of the complete tree uses one term per endpoint
and one per selected line. The former uses the total length of its
internal connecting tree, so it is bounded by the sum over its edges. -/
@[expose] noncomputable def PhysicalFieldRegularAllocatedHistory.treeReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT) (s : ℝ) : ℝ :=
  (∑ v, Real.sqrt (s * vacuumInputConnectingLength
    ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v))) +
      ∑ l : a.Line, Real.sqrt (s * a.selectedLength hT u l)

/-- The long-tree exponent follows from the path inequality on the
same lengths used in the split. -/
theorem PhysicalFieldRegularAllocatedHistory.longTree_sqrt_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT)
    {s H : ℝ} (hs : 0 ≤ s) (hH : D.shapeConstant ≤ H)
    (h : vacuumTreeSystole T / 4 ≤ a.treeLength hT u) :
    Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s) ≤ a.treeReserve hT u s := by
  let t : Fin (k+1) ⊕ a.Line → ℝ := Sum.elim
    (fun v => vacuumInputConnectingLength ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v))
    (a.selectedLength hT u)
  have ht (i : Fin (k+1) ⊕ a.Line) : 0 ≤ t i := by
    rcases i with v | l
    · exact vacuumInputConnectingLength_nonneg _
    · exact momentumNorm_nonneg _
  have he : (∑ i, t i) = a.treeLength hT u := Fintype.sum_sum_type _
  have hr : (∑ i, Real.sqrt (s * t i)) = a.treeReserve hT u s := Fintype.sum_sum_type _
  have hb := finiteVolumeWinding_sqrt_length_le Finset.univ s t (fun _ => s)
    hs (fun i _ => ht i) (fun _ _ => le_rfl)
    ((T.scale : ℝ) / (24 * H)) (he ▸ (vacuumTreeSystole_quarter_ge D hT hH).trans h)
  have hH' : 0 < H := D.shapeConstant_pos.trans_le hH
  rw [hr] at hb
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (24 * H))]
  convert hb using 2 <;> ring

/-- The nonprincipal images of any two original slots of a short
field tree can spend the same three-quarter-period reserve. -/
theorem PhysicalFieldRegularAllocatedHistory.shortLift_slotImageMass_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m n : ℕ} {e : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T e k n) (u : a.Lifts hT)
    (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (b w : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))))
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hMass : Summable (fun x : HexCoord => firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖)) :
    let strip (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
      ‖physicalVacuumNativeSiteImage S O j (a.liftedSlot hT u b) (a.liftedSlot hT u w) γ.val‖
    Summable strip ∧ (∑' γ, strip γ) ≤ Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      ∑' x : HexCoord, firstIntegrationSpatialWeight μ x *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖ := by
  exact physicalVacuumNativeSiteImage_mass_le_of_quarterSystole S O j _ _ hμ
    (a.shortLift_pair_lt hT u hu _ _ (a.liftedSlot_mem hT u b) (a.liftedSlot_mem hT u w)).le hMass

end TiltedIsing.Impl.RG.Packet3

