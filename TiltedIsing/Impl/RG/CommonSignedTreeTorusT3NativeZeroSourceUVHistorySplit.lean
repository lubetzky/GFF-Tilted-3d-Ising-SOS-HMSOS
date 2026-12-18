-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVSplitFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPrincipal
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
import Mathlib.Tactic

/-! # The length split on an original native ultraviolet history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A regular source-free torus tuple has ordinary planar reference
patterns with embedded endpoint charts and exactly its original projection.
The empty source carrier excludes every free-source constructor. -/
theorem physicalT3_nativeUV_regularReferenceLifts
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTreesInputPattern (p v)) : ℝ) <
      min F.cstar (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    ∃ (q : Fin k → RGPlanarPattern)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (q v) : Set HexVertex)),
      (∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (q v)) : Set HexCoord)) ∧
      (∀ v, (p v).map id Subtype.val = TorusFirstTreesPlanarInput.project T (.inl (q v)) (hi v)) ∧
      (∀ v, rgPlanarPatternSize (q v) = rgTorusPatternSize (torusFirstTreesInputPattern (p v))) := by
  have h (v : Fin k) :
      ∃ (q : RGPlanarPattern) (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset q : Set HexVertex)),
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset q) : Set HexCoord) ∧
        (p v).map id Subtype.val = TorusFirstTreesPlanarInput.project T (.inl q) hi ∧
        rgPlanarPatternSize q = rgTorusPatternSize (torusFirstTreesInputPattern (p v)) := by
    cases hp : p v with
    | inl P =>
      have hv := hsmall v
      rw [hp] at hv
      obtain ⟨q, hi, hProj, hSize, _, hChart⟩ := lastMode_movingVacuum_regularLift_of_small F hT P hv
      exact ⟨q, hi, hChart, congrArg Sum.inl hProj.symm, hSize⟩
    | inr e => exact (Finset.notMem_empty _ e.property).elim
  choose q hi hq using h
  exact ⟨q, hi, fun v => (hq v).1, fun v => (hq v).2.1, fun v => (hq v).2.2⟩

/-- All retained and residual positions of the short native lift lie
within a quarter of the systole after reflecting to Fourier coordinates.
The complete footprint embeds in the site quotient. -/
theorem physicalT3_nativeUV_shortFootprint
    {k q : ℕ} (T : RGTorusShape) (p : Fin (k+1) → FirstTreeCanonicalInput)
    (u : Fin (k+1) → HexCoord)
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → Fin (k+1)) (history : ContractionHistory q tree.toList.length)
    (hc : ContractionHistoryCompatible tree.toList b w history)
    (root : Fin (k+1)) (x y : Fin q → HexVertex)
    (hx : ∀ a, x a ∈ rgPlanarPatternSupportFinset (p (b a)).1)
    (hy : ∀ d, y d ∈ rgPlanarPatternSupportFinset (p (w d)).1) :
    let X a := (x a).1 + u (b a)
    let Y d := (y d).1 + u (w d)
    let len := (∑ v, vacuumInputConnectingLength (.inl (p v).1)) +
      ∑ l, momentumNorm (rgIntegerDisplacement
        (X (jetKernelOneStepHistoryBlackEmbedding history l) -
          Y (jetKernelOneStepHistoryWhiteEmbedding history l)))
    len < vacuumTreeSystole T / 4 →
    let footprint := witnessFirstStepPlanarVacuumCells
      ⟨k, fun v => firstBulkInputTranslation (u v) (p v)⟩
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (footprint : Set HexCoord) ∧
      ∀ a d, let z := torusFirstStepModeCoordinates (X a) - torusFirstStepModeCoordinates (Y d)
      momentumNorm (rgIntegerDisplacement z) ≤ vacuumTreeSystole T / 4 := by
  intro X Y len hLen footprint
  have h := physicalT3_nativeUVFootprint_diameter_and_injOn T p u tree htree b w history hc root x y hx hy
  dsimp only at h
  simp only [vacuumTree_distance_eq] at h
  have hS : 0 ≤ vacuumTreeSystole T := by
    obtain ⟨_, _, hs⟩ := (vacuumTreeSystole_spec T).1
    rw [hs]
    exact momentumNorm_nonneg _
  refine ⟨h.2 (show len < vacuumTreeSystole T by linarith), ?_⟩
  intro a d z
  have memX : X a ∈ footprint := by
    rw [show footprint = _ from lastMode_movingVacuumCells_independentTranslation p u]
    exact Finset.mem_biUnion.mpr ⟨b a, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(x a).1, Finset.mem_image_of_mem _ (hx a), rfl⟩⟩
  have memY : Y d ∈ footprint := by
    rw [show footprint = _ from lastMode_movingVacuumCells_independentTranslation p u]
    exact Finset.mem_biUnion.mpr ⟨w d, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(y d).1, Finset.mem_image_of_mem _ (hy d), rfl⟩⟩
  have hdist : momentumNorm (rgIntegerDisplacement (X a - Y d)) ≤ len := h.1 _ memX _ memY
  have hEq : momentumNorm (rgIntegerDisplacement z) =
      momentumNorm (rgIntegerDisplacement (X a - Y d)) := by
    unfold z momentumNorm
    congr 1
    simp only [torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
    ring
  exact (hEq ▸ hdist).trans hLen.le

/-- The full cutoff-zero site row splits against the planar contractions
on its root-pinned fibre. Shortness implies that the whole footprint
embeds and that every covariance displacement lies within a quarter
period, including residual entries. Long lifts retain the original
length reserve and their own signed contraction. -/
theorem physicalT3_nativeUVHistory_lengthSplit_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0)
    (p : Fin (k+1) → RGPlanarPattern)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v)) : Set HexCoord))
    (hproj : ∀ v, (i.1 v).map id Subtype.val =
      TorusFirstTreesPlanarInput.project T (.inl (p v)) (hi v))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTreesInputPattern (i.1 v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    (root : Fin (k+1)) (t : rgPeriodLattice T.basis)
    (hImage : ∀ (a w : Fin (Fintype.card Q[T])) (x y : HexCoord),
      (x : Q[T]) = rgBerezinCoordinateIndex T a →
      (y : Q[T]) = rgBerezinCoordinateIndex T w →
      let image := physicalVacuumNativeSiteImage S O 0 x y
      let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
      Summable (fun γ => ‖image γ‖) ∧ HasSum image (C a w)) :
    let P (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (p v)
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
    let torus := physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i
    let Γ := rgPeriodLattice T.basis
    let U := {u : Fin (k+1) → Γ // u root = t}
    let R := Fin (firstTreeRoleCount role .fastBlack - tree.toList.length)
    let J := Fin (k+1) ⊕ Fin tree.toList.length ⊕ ((R × R) × {γ : Γ // γ ≠ 0})
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
      (∀ l, (x l : Q[T]) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex)) ∧
      let image a w (γ : Γ) := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws w))
        (torusFirstStep_periodModeEquiv T γ)
      let pos (u : U) l := x l + (u.val (slot l).1).val
      let plane (u : U) :=
        let p' v := lastModeUVTranslateInput (u.val v).val (P v)
        let plan v := vacuumPlanarAllocatedAmplitude F β ξ cut.cutoff.weights (p' v) []
        let M := torusFirstStepModeCoordinates
        let Cplane a w := physicalVacuumNativeLatticeRow S.family S.member O 0
          (M (pos u (bs a)) - M (pos u (ws w)))
        outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan Cplane
      let bb l := bs (jetKernelOneStepHistoryBlackEmbedding history l)
      let ww l := ws (jetKernelOneStepHistoryWhiteEmbedding history l)
      let len (u : U) :=
        (∑ v, vacuumInputConnectingLength (P v)) +
        ∑ l, momentumNorm (rgIntegerDisplacement (pos u (bb l) - pos u (ww l)))
      let cutoff := vacuumTreeSystole T / 4
      ∃ u₀ : U,
        (∀ u, len u₀ ≤ len u) ∧
        (∀ u, len u < cutoff ↔ u = u₀ ∧ len u₀ < cutoff) ∧
        (∀ u (s : ℝ), 0 ≤ s → cutoff ≤ len u → Real.sqrt (s * cutoff) ≤
          (∑ v, Real.sqrt (s * vacuumInputConnectingLength (P v))) +
            ∑ l, Real.sqrt (s * momentumNorm (rgIntegerDisplacement (pos u (bb l) - pos u (ww l))))) ∧
        (∀ u, len u < cutoff →
          let footprint := witnessFirstStepPlanarVacuumCells
            ⟨k, fun v => firstBulkInputTranslation (u.val v).val (p v,false)⟩
          Set.InjOn (QuotientAddGroup.mk' Γ) (footprint : Set HexCoord) ∧
          ∀ a w, let d := torusFirstStepModeCoordinates (pos u (bs a)) -
            torusFirstStepModeCoordinates (pos u (ws w))
          momentumNorm (rgIntegerDisplacement d) ≤ cutoff) ∧
        let row : ({u : Unit // len u₀ < cutoff} × J) ⊕
            ({u : Unit // ¬ len u₀ < cutoff} ⊕ {u : U // ¬ len u < cutoff}) → ℂ :=
          Sum.elim (fun z => vacuumShortLiftChanges tree f.blackVertex f.whiteVertex history
            sign amp Ctor image u₀.val z.2)
            (Sum.elim (fun _ => torus) (fun u => -plane u.val))
        Summable (fun j => ‖row j‖) ∧ HasSum row (torus - ∑' u, plane u) := by
  intro P word slot label role f bs ws tree history sign amp C Ctor torus Γ U R J
  obtain ⟨hRow, x, hx, hPlan⟩ := physicalT3_nativeUVHistoryRow_eq_BBF_and_principalTranslations
    F β hβ ξ hξ hT G hy S O cut r i p hi hchart hproj hsmall
  refine ⟨x, hx, ?_⟩
  intro image pos plane bb ww len cutoff
  have hCompat : ContractionHistoryCompatible tree.toList f.blackVertex f.whiteVertex history :=
    (Finset.mem_filter.mp i.2.2.2.1.property).2
  let left l := f.blackVertex (jetKernelOneStepHistoryBlackEmbedding history l)
  let right l := f.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding history l)
  have hEnds (l : Fin tree.toList.length) :
      s(left l, right l) = s((tree.toList.get l).1.1, (tree.toList.get l).1.2) :=
    contractionHistoryCompatible_get tree.toList f.blackVertex f.whiteVertex history hCompat l
  let e := vacuumPinnedLineLiftEquiv tree i.2.2.1.property left root t
  let d l := x (bb l) - x (ww l)
  let intern v := vacuumInputConnectingLength (P v)
  let u₀ := e.symm fun l => vacuumTreeShortestShift Γ (d l)
  have he (u : U) (l : Fin tree.toList.length) :
      d l + (e u l).val = pos u (bb l) - pos u (ww l) := by
    rw [show e u l = u.val (left l) - u.val (right l) from
      vacuumPinnedLineLiftEquiv_apply tree i.2.2.1.property left right hEnds root t u l]
    change x (bb l) - x (ww l) + ((u.val (left l)).val - (u.val (right l)).val) =
      pos u (bb l) - pos u (ww l)
    unfold pos left right bb ww
    change x _ - x _ + (_ - _) = (x _ + _) - (x _ + _)
    abel
  have hGeo := vacuumPinnedLineLift_lengthSplit T e d intern
    (fun _ => vacuumInputConnectingLength_nonneg _) cutoff 0 le_rfl (le_refl _)
  change (∀ u, (∑ v, intern v) + ∑ l, momentumNorm (rgIntegerDisplacement (d l + (e u₀ l).val)) ≤
    (∑ v, intern v) + ∑ l, momentumNorm (rgIntegerDisplacement (d l + (e u l).val))) ∧ _ at hGeo
  simp only [he] at hGeo
  have hMin : ∀ u, len u₀ ≤ len u := hGeo.1
  have hShort : ∀ u, len u < cutoff ↔ u = u₀ ∧ len u₀ < cutoff := hGeo.2.1
  refine ⟨u₀, hMin, hShort, ?_, ?_, ?_⟩
  · intro u s hs hu
    have h :=
      (vacuumPinnedLineLift_lengthSplit T e d intern (fun _ => vacuumInputConnectingLength_nonneg _)
        cutoff s hs (le_refl _)).2.2
    simp only [he] at h
    exact h u hu
  · intro u hu
    let B a : HexVertex := (x (bs a), decide ((label (bs a)).2 = 0))
    let W a : HexVertex := (x (ws a), decide ((label (ws a)).2 = 0))
    have hB a : B a ∈ rgPlanarPatternSupportFinset (p (f.blackVertex a)) := (hx (bs a)).2
    have hW a : W a ∈ rgPlanarPatternSupportFinset (p (f.whiteVertex a)) := (hx (ws a)).2
    exact physicalT3_nativeUV_shortFootprint T (fun v => (p v,false)) (fun v => (u.val v).val)
      tree i.2.2.1.property f.blackVertex f.whiteVertex history hCompat root B W hB hW hu
  · intro row
    have hEntries (a w : Fin (firstTreeRoleCount role .fastBlack)) :
        Summable (fun γ => ‖image a w γ‖) ∧ HasSum (image a w) (Ctor a w) := by
      let μ := (torusFirstStep_periodModeEquiv T).toEquiv
      obtain ⟨ha, hs⟩ := hImage (label (bs a)).1 (label (ws w)).1 (x (bs a)) (x (ws w))
        (hx (bs a)).1 (hx (ws w)).1
      let value := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws w))
      change Summable (fun γ => ‖value γ‖) at ha
      change HasSum value (Ctor a w) at hs
      change Summable ((fun γ => ‖value γ‖) ∘ μ) ∧ HasSum (value ∘ μ) (Ctor a w)
      exact ⟨μ.summable_iff.mpr ha, μ.hasSum_iff.mpr hs⟩
    let principal (u : U) := outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp
      (fun a w => image a w (u.val (f.blackVertex a) - u.val (f.whiteVertex w)))
    have hPrincipal (u : U) : principal u = plane u := hPlan u.val
    let row' : ({u : Unit // len u₀ < cutoff} × J) ⊕
        ({u : Unit // ¬ len u₀ < cutoff} ⊕ {u : U // ¬ len u < cutoff}) → ℂ :=
      Sum.elim (fun z => vacuumShortLiftChanges tree f.blackVertex f.whiteVertex history
        sign amp Ctor image u₀.val z.2)
        (Sum.elim (fun _ => outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp Ctor)
          (fun u => -principal u.val))
    have h := vacuumPinnedHistory_lengthSplit_hasSum tree i.2.2.1.property f.blackVertex
      f.whiteVertex history hCompat sign amp Ctor image root t
      (fun a w => (hEntries a w).1) (fun a w => (hEntries a w).2) len cutoff u₀ hShort
    change Summable (fun j => ‖row' j‖) ∧ HasSum row'
      (outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp Ctor - ∑' u, principal u) at h
    have hRows (j : ({u : Unit // len u₀ < cutoff} × J) ⊕
        ({u : Unit // ¬ len u₀ < cutoff} ⊕ {u : U // ¬ len u < cutoff})) : row' j = row j := by
      rcases j with z | (z | z)
      · rfl
      · exact hRow.symm
      · exact congrArg Neg.neg (hPrincipal z.val)
    rw [← hRow, tsum_congr hPrincipal] at h
    exact ⟨h.1.congr (fun j => congrArg norm (hRows j)), h.2.congr_fun (fun j => (hRows j).symm)⟩

end

end TiltedIsing.Impl.RG.Packet3
