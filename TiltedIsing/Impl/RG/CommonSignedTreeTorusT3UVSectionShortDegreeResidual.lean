-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusStencil
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVProjectedPatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
import Mathlib.Tactic

/-! # The absorbed short UV residual with projected patches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped InnerProductSpace

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The full absorbed residual of a positive-degree native history uses the
projected patch determinants of all owners on the supplied lift. Its emitted
degree and the selected tree leave `k + degree/2` missing pairs. -/
theorem physicalT3_uvTupleShortResidual_le_of_projectedStencils_allDegrees
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k m₀ : ℕ} (h : PhysicalTorusOuterHistory J (k+1) m₀)
    (hdegree : 0 < physicalT3OuterEmittedDegree h)
    (P' : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P' v).support : Set HexVertex))
    (hp : ∀ v, (h.1 v).map id Subtype.val = (P' v).project T (hi v))
    (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (hlift : ∀ v x, x ∈ (P' v).support → o (x.1 : X[T]) = x.1)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching) (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η M A₀ : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) :
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun k => kasteleynSymbol w k * symbol k - 1)
      (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (P' v)
    let pairs := ∑ v, (patch v).1
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let detMass := ∏ v, ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch (fat v) (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist (C.submatrix l m)‖ *
      detMass ≤
        (Real.exp (η*pairs) * (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
          (4 * Real.exp 4)^(k + physicalT3OuterEmittedDegree h / 2) := by
  intro symbol χs hSpec hRest label role f l m tree hist C patch pairs missing detMass
  let lift i := o (rgBerezinCoordinateIndex T i)
  let q := firstTreeRoleCount role .fastBlack
  let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (P' v) (hi v)
  have hcard : Fintype.card (Σ v, Fin (patch v).1) = pairs := by
    simp [pairs, Fintype.card_sigma]
  let e : Fin pairs ≃ Σ v, Fin (patch v).1 := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨white,black,hwb,hbw,hremoved⟩ :=
    physicalT3_uvProjectedPatch_pairedSlots h P' hi hp o hlift L Pmatch fat
  let eb : Fin q ↪ Fin pairs := white.trans e.symm.toEmbedding
  let ew : Fin q ↪ Fin pairs := black.trans e.symm.toEmbedding
  let b (a : Fin pairs) := (e a).1
  let xB (v : Fin (k+1)) := (patch v).2.2.black
  let xW (v : Fin (k+1)) := (patch v).2.2.white
  let yB (a : Fin pairs) := xB (e a).1 (e a).2
  let yW (a : Fin pairs) := xW (e a).1 (e a).2
  let siteB (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (yW a : X[T])
  let siteW (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (yB a : X[T])
  have hsiteB (a : Fin pairs) : (yW a : X[T]) = rgBerezinCoordinateIndex T (siteB a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hsiteW (a : Fin pairs) : (yB a : X[T]) = rgBerezinCoordinateIndex T (siteW a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hyw (a : Fin q) : yW (eb a) = lift (l a) := by
    change xW (e (e.symm (white a))).1 (e (e.symm (white a))).2 = _
    rw [e.apply_symm_apply]
    exact (hwb a).2
  have hyb (a : Fin q) : yB (ew a) = lift (m a) := by
    change xB (e (e.symm (black a))).1 (e (e.symm (black a))).2 = _
    rw [e.apply_symm_apply]
    exact (hbw a).2
  have hl : siteB ∘ eb = l := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    change rgBerezinCoordinateIndex T (siteB (eb a)) = _
    rw [← hsiteB, hyw]
    exact ho _
  have hm : siteW ∘ ew = m := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    change rgBerezinCoordinateIndex T (siteW (ew a)) = _
    rw [← hsiteW, hyb]
    exact ho _
  have hb : b ∘ eb = f.blackVertex := by
    funext a
    change (e (e.symm (white a))).1 = _
    rw [e.apply_symm_apply]
    exact (hwb a).1
  have hw : b ∘ ew = f.whiteVertex := by
    funext a
    change (e (e.symm (black a))).1 = _
    rw [e.apply_symm_apply]
    exact (hbw a).1
  let C₀ := C.submatrix siteB siteW
  have hC₀ : C₀.submatrix eb ew = C.submatrix l m := by
    change C.submatrix (siteB ∘ eb) (siteW ∘ ew) = _
    rw [hl, hm]
  let bad := Finset.univ.filter (fun a : Fin pairs => ¬(patch (e a).1).2.2.IsInterior (e a).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card (fun v => (patch v).2.2) e
  have hcomplete (a : Fin pairs) (ha : a ∉ bad) :
      (patchT (e a).1).patch (e a).2 ≠ none ∧
        ∀ u, ∃ u', (patchT (e a).1).patch u' = (patchT (e a).1).patch (e a).2 ∧
          xW (e a).1 u' = xB (e a).1 (e a).2 + honeycombOffset u := by
    have hint : (patch (e a).1).2.2.IsInterior (e a).2 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have hh := vacuumFirstChange_patchInterior_translate (patch (e a).1).2.2 0 (e a).2 hint
    simpa only [patchT, vacuumFirstChange_projectPatch, xB, xW, add_zero] using hh
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
  have hFourier (a u : Fin pairs) : C₀ a u = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol (π (yW a) - π (yB u)) :=
    physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O w d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr 0 _ _ _ _ (hsiteB a) (hsiteW u)
  obtain ⟨B₀,W₀,hCW,hB₀,hW₀⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr 0 M hM hSpec
  have hbound := physicalField_torusPatchResidual_of_stencilMass
    S O 0 w hy₀ hy₁ hy₂ patchT e tree b b eb ew (fun _ => rfl) hist
    xB xW yB (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete
    hη (Real.sqrt_nonneg M) hA₀ hA₀η C₀ (B₀ ∘ siteB) (W₀ ∘ siteW)
    (fun a u => hCW (siteB a) (siteW u)) (fun a => hB₀ (siteB a))
    (fun u => hW₀ (siteW u)) hFourier hRest
  rw [hC₀, hb, hw, hbad] at hbound
  have htree := wickSpanningTrees_card h.2.2.1.property
  change tree.card + 1 = Fintype.card (Fin (k+1)) at htree
  have hlen : tree.toList.length = k := by
    rw [Finset.length_toList]
    simp only [Fintype.card_fin] at htree
    omega
  have hdegreeEq : firstTreeRoleCount role .external = physicalT3OuterEmittedDegree h := rfl
  change 2 * (Fintype.card (Σ v, Fin (patch v).1) - q) = firstTreeRoleCount role .external at hremoved
  rw [hcard, hdegreeEq] at hremoved
  have hborder : pairs - q + tree.toList.length = k + physicalT3OuterEmittedDegree h / 2 := by omega
  rw [vacuumFirstChange_borderCost, hborder] at hbound
  exact hbound

end TiltedIsing.Impl.RG.Packet3
