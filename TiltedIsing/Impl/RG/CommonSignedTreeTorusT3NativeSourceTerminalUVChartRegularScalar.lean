-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRegularPrincipal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCircleAllocatedEquation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum

/-! # The signed short covariance telescope before receiving -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The short covariance marks on the original allocated torus history,
with the scalar prefactor supplied before attaching any exterior receiver. -/
@[expose] noncomputable def physicalFieldRegularShortCovarianceMark
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} {word : Fin (m+1) → E}
    (j : Fin 2) (sign : ℂ) (a : PhysicalFieldRegularAllocatedHistory D T word k n)
    (u : a.Lifts hT) : a.Change → ℂ :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
    (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let x := a.referenceSlot hT
  let image b w (γ : rgPeriodLattice T.basis) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  let amp v := sourceDirectionalDerivative
    (sourceAllocatedDirections a.1 (fun l => Pi.single (word l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  vacuumShortLiftChanges i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    sign amp C image u.val.1

/-- At a regular allocated lift the signed covariance marks subtract the
unphased planar scalar in the transported torus order. The product of
the emitted site gauges is attached to the torus scalar and its marks. -/
theorem physicalFieldRegularScalar_hasSum_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O 0 p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 i k))
    {E : Finset CoefficientRgEdge} {k m n : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k n) (u : a.Lifts hT) :
    let i := a.outer
    let words := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let es := firstTreeRoleExternalSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let cutoff := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let C := cutoff.submatrix (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign hist : ℂ)
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (word l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let x := a.referenceSlot hT
    let image b w (γ : rgPeriodLattice T.basis) :=
      physicalVacuumNativeSiteImage S O 0 (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
    let gauge l := if (slots (es l)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (a.liftedSlot hT u (es l))
      else torusFirstTreesWhiteSiteGauge G.twist (a.liftedSlot hT u (es l))
    let row := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0
      (sign * ∏ l, gauge l) a u
    let allocPlane v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights
      ((a.planarLiftEquiv hT u).val.val.val.1 v)
      (sourceAllocatedDirections a.1 (vacuumLiftedSourceEdge T (Subtype.val ∘ word)
        (a.planarLiftEquiv hT u).val.val.val.2) v)
    let planeCov : Matrix _ _ ℂ := fun b w => physicalVacuumNativeLatticeRow S.family S.member O 0
      (torusFirstStepModeCoordinates (a.liftedSlot hT u (bs b)) -
        torusFirstStepModeCoordinates (a.liftedSlot hT u (ws w)))
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist cutoff word i a.1 * (∏ l, gauge l) -
        outerBBFProduct tree f.blackVertex f.whiteVertex hist sign allocPlane planeCov) := by
  intro i words slots role f bs ws es tree hist cutoff C sign alloc x image gauge row allocPlane planeCov
  let slot := firstTreeInputSlotEnum words
  have hxq (l : Fin (Fintype.card (FirstTreeInputSlot words))) :
      (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (slots l).1 := by
    have hs := (a.liftedSlot_spec hT u l).1
    change ((x l + (u.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
      rgBerezinCoordinateIndex T (slots l).1 at hs
    have he : ((x l + (u.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        (x l : HexCoord ⧸ rgPeriodLattice T.basis) := QuotientAddGroup.eq_iff_sub_mem.mpr (by
      change x l + (u.val.1 (slot l).1).val - x l ∈ rgPeriodLattice T.basis
      simp)
    exact he.symm.trans hs
  have hcov b w : Summable (fun γ => ‖image b w γ‖) ∧ HasSum (image b w) (C b w) := by
    have h := himage (x (bs b)) (x (ws w)) (slots (bs b)).1 (slots (ws w)).1
      (hxq (bs b)) (hxq (ws w))
    exact vacuumSiteImage_pullbackPeriod S O 0 _ _ _ h.1 h.2
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  obtain ⟨x',hx'⟩ := physicalFieldRegularPrincipal_eq_allocatedPlanar_of_reference
    D β hβ ξ hξ hT cut hy₀ hy₁ hy₂ S O i a.2.1.property.1 word a.1
    R.endpoint R.embedded R.source R.aligned R.projects R.small R.incident
  have hxx : x' = x := by
    funext l
    let v := (slot l).1
    let d := u.val.1 v
    let colour := decide ((slots l).2 = 0)
    have h1 : ((x' l + d.val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        rgBerezinCoordinateIndex T (slots l).1 ∧
        (x' l + d.val, colour) ∈ ((lastModeUVTranslateInput d.val (R.endpoint v)).support : Set HexVertex) :=
      (hx' u).1 l
    have h2 : ((x l + d.val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        rgBerezinCoordinateIndex T (slots l).1 ∧
        (x l + d.val, colour) ∈ ((lastModeUVTranslateInput d.val (R.endpoint v)).support : Set HexVertex) :=
      a.liftedSlot_spec hT u l
    have hq : quotientHex (rgPeriodLattice T.basis) (x' l + d.val, colour) =
        quotientHex (rgPeriodLattice T.basis) (x l + d.val, colour) :=
      Prod.ext (h1.1.trans h2.1.symm) rfl
    have he := lastModeUVTranslateInput_injOn T d (R.endpoint v) (R.embedded v) h1.2 h2.2 hq
    exact add_right_cancel (congrArg Prod.fst he)
  subst x'
  let L : Matrix _ _ ℂ := fun b w =>
    image b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w))
  have hp : outerBBFProduct tree f.blackVertex f.whiteVertex hist
      (sign * ∏ l, gauge l) alloc L =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist sign allocPlane planeCov := by
    have h := (hx' u).2 0 sign (fun _ => 1)
    change outerBBFProduct tree f.blackVertex f.whiteVertex hist
      (sign * ∏ l, gauge l * 1) alloc L =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist
        (sign * ∏ _ : Fin (firstTreeRoleCount role .external), (1 : ℂ)) allocPlane planeCov at h
    simpa only [mul_one, Finset.prod_const_one] using h
  have ht := physicalT3OuterAllocatedBBFFactor_eq_outerBBFProduct
    D β ξ hT cut G.twist cutoff word i a.1
  change physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist cutoff word i a.1 =
    outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C at ht
  rw [ht, ← hp]
  have he : outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C * (∏ l, gauge l) =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist (sign * ∏ l, gauge l) alloc C := by
    simp only [outerBBFProduct]
    ring
  rw [he]
  exact vacuumShortLiftChanges_hasSum_of_images tree i.2.2.1.property
    f.blackVertex f.whiteVertex hist (sign * ∏ l, gauge l) alloc C image
    (fun b w => (hcov b w).1) (fun b w => (hcov b w).2) u.val.1

end TiltedIsing.Impl.RG.Packet3
