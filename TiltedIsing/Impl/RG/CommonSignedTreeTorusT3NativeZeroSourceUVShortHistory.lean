-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootedHistoryFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPrincipal
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortOrder
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # The signed marked difference to an embedded native principal row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

noncomputable section

/-- The absolute mass of the selected-line and residual-column marks
at one pinned lift of an original native UV history. -/
@[expose] def physicalT3NativeUVShortChangeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords i.1))) → HexCoord)
    (u : Fin (k+1) → rgPeriodLattice T.basis) : ℝ :=
  let words := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let image a b (γ : rgPeriodLattice T.basis) := physicalVacuumNativeSiteImage S O 0 (x (bs a))
    (x (ws b)) (torusFirstStep_periodModeEquiv T γ)
  ∑' c, ‖vacuumShortLiftChanges i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    (physicalVacuumOrderSign 0 i) amp (C.submatrix (Prod.fst ∘ label ∘ bs)
      (Prod.fst ∘ label ∘ ws)) image u c‖

/-- On any reference lift of a regular unmarked tuple, the selected-line
and grouped-cofactor marks sum to the exact difference of the native torus
row and the principal planar row at the supplied shifts. The agreement
is at fixed history, with the phase in the images retained. -/
theorem physicalT3_nativeUVShortHistory_hasSum_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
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
      F.cstar * (T.scale : ℝ)) :
    let Γ := rgPeriodLattice T.basis
    let P (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (p v)
    let words := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let sign := physicalVacuumOrderSign 0 i
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (i.1 v)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let Ctor := C.submatrix (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
    (∀ a b (x y : HexCoord),
      (x : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T a →
      (y : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T b →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 x y γ‖) ∧
        HasSum (physicalVacuumNativeSiteImage S O 0 x y) (C a b)) →
    ∀ (x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex)) →
    ∀ u : Fin (k+1) → Γ,
      let image a b (γ : Γ) := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws b))
        (torusFirstStep_periodModeEquiv T γ)
      let row := vacuumShortLiftChanges tree f.blackVertex f.whiteVertex history sign amp Ctor image u
      let torus := physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i
      let P' v := lastModeUVTranslateInput (u v).val (P v)
      let x' l := x l + (u (slot l).1).val
      let planar := physicalT3NativeUVPrincipalHistoryRow F β ξ cut.cutoff.weights
        (physicalVacuumNativeLatticeRow S.family S.member O 0) P' i.2 x'
      Summable (fun c => ‖row c‖) ∧ HasSum row (torus - planar) := by
  intro Γ P words slot label role f bs ws tree history sign amp C Ctor hImage x hx u image row
    torus P' x' planar
  obtain ⟨hTorus, y, hy, hPlan⟩ := physicalT3_nativeUVHistoryRow_eq_BBF_and_principalTranslations
    F β hβ ξ hξ hT G hy S O cut r i p hi hchart hproj hsmall
  have hxy : y = x := by
    funext l
    exact congrArg Prod.fst (hi (slot l).1 (hy l).2 (hx l).2
      (Prod.ext ((hy l).1.trans (hx l).1.symm) rfl))
  subst y
  have hcov (a b : Fin (firstTreeRoleCount role .fastBlack)) :
      Summable (fun γ => ‖image a b γ‖) ∧ HasSum (image a b) (Ctor a b) := by
    let e := (torusFirstStep_periodModeEquiv T).toEquiv
    obtain ⟨ha, hs⟩ := hImage (label (bs a)).1 (label (ws b)).1 (x (bs a)) (x (ws b))
      (hx (bs a)).1 (hx (ws b)).1
    let value := physicalVacuumNativeSiteImage S O 0 (x (bs a)) (x (ws b))
    change Summable (fun γ => ‖value γ‖) at ha
    change HasSum value (Ctor a b) at hs
    change Summable ((fun γ => ‖value γ‖) ∘ e) ∧ HasSum (value ∘ e) (Ctor a b)
    exact ⟨e.summable_iff.mpr ha, e.hasSum_iff.mpr hs⟩
  have h := vacuumShortLiftChanges_hasSum_of_images tree i.2.2.1.property f.blackVertex
    f.whiteVertex history sign amp Ctor image (fun a b => (hcov a b).1)
    (fun a b => (hcov a b).2) u
  refine ⟨h.1, ?_⟩
  have hp : outerBBFProduct tree f.blackVertex f.whiteVertex history sign amp
      (fun a b => image a b (u (f.blackVertex a) - u (f.whiteVertex b))) = planar := hPlan u
  change HasSum row (physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i - planar)
  rw [hTorus, ← hp]
  exact h.2

end

end TiltedIsing.Impl.RG.Packet3
