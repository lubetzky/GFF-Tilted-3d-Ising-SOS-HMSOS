-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarPrincipal
import Mathlib.Tactic

/-! # Principal contractions of the source-free native UV histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem nativeUV_translateInput_zero (p : RGPlanarPattern) :
    lastModeUVTranslateInput 0 (.inl p) = .inl p := by
  change Sum.inl (firstBulkTranslatePattern 0 p) = Sum.inl p
  apply congrArg Sum.inl
  apply hmsosRgPlanarEdges_injective
  rw [firstBulkTranslatePattern_edges]
  have hz : rgTranslatePlanarEdge 0 = id := by
    funext e
    simp [rgTranslatePlanarEdge, translateHex]
  rw [hz, Finset.image_id]

private theorem nativeUV_liftChart_translate (p : RGPlanarPattern) (d : HexCoord) :
    torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (firstBulkTranslatePattern d p)) =
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p)).image (fun x => x + d) := by
  rw [firstBulkPlanarSupport_translate p _ d (firstBulkTranslatePattern_set d p)]
  unfold torusFirstTreesLiftChart
  rw [Finset.image_image, Finset.image_union, Finset.image_union]
  congr 1
  · rw [Finset.image_image]
    rfl
  · simp only [Finset.biUnion_image, Finset.image_biUnion]
    apply Finset.biUnion_congr rfl
    intro v _
    simp only [Finset.image_image, Function.comp_def]
    apply Finset.image_congr
    intro i _
    exact congrArg Prod.fst (lozengeNeighbor_translateHex d v i)

/-- One choice of native ultraviolet slot lifts represents the principal
BBF contraction after every independent endpoint period shift. The
matrix images keep their twist gauges, which are absorbed into the
original vertex amplitudes when read as planar contractions. -/
theorem physicalT3_nativeUVHistoryRow_eq_BBF_and_principalTranslations
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) k 0)
    (p : Fin k → RGPlanarPattern)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v)) : Set HexCoord))
    (hproj : ∀ v, (i.1 v).map id Subtype.val =
      TorusFirstTreesPlanarInput.project T (.inl (p v)) (hi v))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTreesInputPattern (i.1 v)) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    let P (v : Fin k) : TorusFirstTreesPlanarInput := .inl (p v)
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let sign := physicalVacuumOrderSign 0 i
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let Ctor := C.submatrix (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i =
        outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp Ctor ∧
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
      (∀ l, (x l : Q[T]) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex)) ∧
      ∀ d : Fin k → rgPeriodLattice T.basis,
        let p' (v : Fin k) := lastModeUVTranslateInput (d v).val (P v)
        let x' l := x l + (d (slot l).1).val
        let plan v := vacuumPlanarAllocatedAmplitude F β ξ cut.cutoff.weights (p' v) []
        let Cimage a w := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws w))
          (torusFirstStep_periodModeEquiv T (d (f.blackVertex a) - d (f.whiteVertex w)))
        let R := torusFirstStepModeCoordinates
        let Cplane a w := physicalVacuumNativeLatticeRow S.family S.member O 0
          (R (x' (bs a)) - R (x' (ws w)))
        outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp Cimage =
          outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan Cplane := by
  intro P word slot label role f bs ws tree history sign amp C Ctor
  obtain ⟨x, hLift⟩ := physicalVacuumHistory_exists_translatableSlotLift G.twist i P hi hproj
  have hLift₀ := hLift 0
  have hTranslate (v : Fin k) : lastModeUVTranslateInput 0 (P v) = P v :=
    nativeUV_translateInput_zero (p v)
  have hx : ∀ l, (x l : Q[T]) = rgBerezinCoordinateIndex T (label l).1 ∧
      (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex) := by
    simpa only [Pi.zero_apply, ZeroMemClass.coe_zero, add_zero, hTranslate] using hLift₀.1
  refine ⟨?_, x, hx, ?_⟩
  · unfold physicalTorusOuterHistoryRow torusFirstStepBBFCoordinateEntry
    unfold torusFirstStepBBFCoordinateSummand outerBBFProduct outerResidualIntegral
    dsimp only [sign, physicalVacuumOrderSign, amp, Ctor, tree, history, f, bs, ws, role, label, word]
    norm_num [Function.comp_def]
    ring
  · intro d p' x' plan Cimage R Cplane
    have hLift' := hLift d
    have hInj (v : Fin k) := lastModeUVTranslateInput_injOn T (d v) (P v) (hi v)
    have hProj (v : Fin k) : (i.1 v).map id Subtype.val = (p' v).project T (hInj v) :=
      (hproj v).trans (lastModeUVTranslateInput_project T (d v) (P v) (hi v)).symm
    have hChart (v : Fin k) (Q : RGPlanarPattern) (hQ : p' v = .inl Q) :
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset Q) : Set HexCoord) := by
      have hEq : firstBulkTranslatePattern (d v).val (p v) = Q := Sum.inl.inj hQ
      rw [← hEq, nativeUV_liftChart_translate]
      intro a ha b hb hab
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      apply congrArg (fun x : HexCoord => x + (d v).val)
      apply hchart v ha₀ hb₀
      simp only [map_add, add_right_cancel_iff] at hab
      exact hab
    let gauge (l : Fin (Fintype.card (FirstTreeInputSlot word))) :=
      if (label l).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (x' l)
      else torusFirstTreesWhiteSiteGauge G.twist (x' l)
    have hLiftGauge : (∏ l, gauge l) = ∏ v, ∏ e ∈ (p' v).edges,
        torusFirstTreesBlackSiteGauge G.twist e.1.1 * torusFirstTreesWhiteSiteGauge G.twist e.2.1 := by
      exact hLift'.2
    have hb (a : Fin (firstTreeRoleCount role .fastBlack)) : (label (bs a)).2 ≠ 0 := by
      have h := firstTreeRoleBlackSlot_role role i.2.1.property a
      intro hz
      by_cases hs : bs a ∈ i.2.1.val <;> simp [role,bs,firstTreeChoiceRole,hz,hs] at h
    have hw (a : Fin (firstTreeRoleCount role .fastBlack)) : (label (ws a)).2 = 0 := by
      have h := firstTreeRoleWhiteSlot_role role i.2.1.property a
      by_contra hz
      by_cases hs : ws a ∈ i.2.1.val <;> simp [role,ws,firstTreeChoiceRole,hz,hs] at h
    let _ : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
      ⟨fun a => Fin.elim0 (i.2.2.2.2 a)⟩
    have hGauge : (∏ v, ∏ e ∈ (p' v).edges,
        torusFirstTreesBlackSiteGauge G.twist e.1.1 * torusFirstTreesWhiteSiteGauge G.twist e.2.1) =
        (∏ a, torusFirstTreesWhiteSiteGauge G.twist (x' (bs a))) *
        ∏ d, torusFirstTreesBlackSiteGauge G.twist (x' (ws d)) := by
      rw [← hLiftGauge, outerOccurrenceGauge_prod_eq_roleBlocks role i.2.1.property gauge]
      change ((∏ a, gauge (bs a)) * ∏ d, gauge (ws d)) *
        (∏ a, gauge (firstTreeRoleExternalSlot role i.2.1.property a)) = _
      simp only [gauge, hb, hw, ite_true, ite_false, Finset.prod_of_isEmpty, mul_one]
    let E : Finset CoefficientRgEdge := ∅
    have hPrincipal := physicalVacuumAllocatedPrincipal_eq_planar_of_incidence F β hβ ξ hξ hT cut
      hy.1 hy.2.1 hy.2.2 S O 0 p' i.1 hInj hChart hProj (fun v _ => hsmall v) (E := E)
      (fun _ => []) (by simp) tree f.blackVertex f.whiteVertex history sign
      (x' ∘ bs) (x' ∘ ws) hGauge
    have hProject : torusFirstStepProjectSources T E 0 = 0 := by
      ext e
      simp [E, torusFirstStepProjectSources]
    have hImage : Cimage = fun a w => physicalVacuumNativeSiteImage S O 0 (x' (bs a)) (x' (ws w)) 0 := by
      funext a w
      exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O 0 (x (bs a)) (x (ws w))
        (d (f.blackVertex a)) (d (f.whiteVertex w))
    rw [hImage]
    simpa only [List.map_nil, sourceDirectionalDerivative, hProject, amp, plan, Cplane,
      Function.comp_apply, R] using hPrincipal

/-- For a source-free history with specified regular planar endpoint lifts,
the principal covariance produces the unphased planar contraction. The
difference from the original site row is the signed first-change sum on
the same forest and occurrences. The cutoff is the native UV cutoff zero. -/
theorem physicalT3_nativeUVHistoryRow_sub_planar_eq_firstChanges_of_lift
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) k 0)
    (p : Fin k → RGPlanarPattern)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v)) : Set HexCoord))
    (hproj : ∀ v, (i.1 v).map id Subtype.val =
      TorusFirstTreesPlanarInput.project T (.inl (p v)) (hi v))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTreesInputPattern (i.1 v)) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    let P (v : Fin k) : TorusFirstTreesPlanarInput := .inl (p v)
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let sign := physicalVacuumOrderSign 0 i
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
    let plan v := vacuumPlanarAllocatedAmplitude F β ξ cut.cutoff.weights (P v) []
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let Ctor := C.submatrix (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
      (∀ l, (x l : Q[T]) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex)) ∧
      let C₀ a d := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws d)) 0
      let R := torusFirstStepModeCoordinates
      let Cplane a d := physicalVacuumNativeLatticeRow S.family S.member O 0
        (R (x (bs a)) - R (x (ws d)))
      physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i -
          outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan Cplane =
        ∑ j, outerBBFFirstChange tree f.blackVertex f.whiteVertex history sign amp amp Ctor C₀ j := by
  intro P word slot label role f bs ws tree history sign amp plan C Ctor
  have h := physicalT3_nativeUVHistoryRow_eq_BBF_and_principalTranslations
    F β hβ ξ hξ hT G hy S O cut r i p hi hchart hproj hsmall
  obtain ⟨hRow, x, hx, hLift⟩ := h
  refine ⟨x, hx, ?_⟩
  intro C₀ R Cplane
  have hTranslate (v : Fin k) : lastModeUVTranslateInput 0 (P v) = P v :=
    nativeUV_translateInput_zero (p v)
  have hPrincipal : outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp C₀ =
      outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan Cplane := by
    simpa only [Pi.zero_apply, sub_self, map_zero, ZeroMemClass.coe_zero, add_zero, P, plan,
      hTranslate, C₀, R, Cplane] using hLift 0
  rw [show physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i = _ from hRow,
    ← hPrincipal]
  exact outerBBFProduct_sub_eq_sum_firstChanges tree i.2.2.1.property
    f.blackVertex f.whiteVertex history sign amp amp Ctor C₀

end

end TiltedIsing.Impl.RG.Packet3
