-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRegularPrincipal
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularRows

/-! # Signed comparison on a regular retained field fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

private theorem fieldLocalGauge_ne_zero (y : Fin 3 → ℂ) (p : HexCoord) (b : Fin 2) :
    (if b = 0 then torusFirstTreesBlackSiteGauge y p else torusFirstTreesWhiteSiteGauge y p) ≠ 0 := by
  split
  · exact mul_ne_zero (Complex.exp_ne_zero _)
      ((torusFirstStepOrientationCharacter y).val_isUnit _).ne_zero
  · exact inv_ne_zero ((torusFirstStepOrientationCharacter y).val_isUnit _).ne_zero

/-- At each absorbed cutoff the short marks sum to the difference
between the actual native torus row and the principal planar field row.
The correction on an emitted factor is the gauge of its own lifted slot. -/
theorem physicalFieldRegularShortTree_hasSum_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (j : Fin 2) (U : Finset (Fin (2*G.modes)))
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {k m : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k G.modes) (u : a.Lifts hT) :
    let row := physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j U a u
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a -
        physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a u) := by
  intro row
  let i := a.outer
  let words := physicalTorusOuterWords i.1
  let slot := firstTreeInputSlotEnum words
  let slots := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let es := firstTreeRoleExternalSlot role i.2.1.property
  let tree := i.2.2.1.val
  let hist := i.2.2.2.1.val
  let cutoff := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
  let C := cutoff.submatrix (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
  let sign := physicalTorusFieldOrderSign (m+1) L U i
  let alloc v := sourceDirectionalDerivative
    (sourceAllocatedDirections a.1 (fun l => Pi.single (word l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  let x := a.referenceSlot hT
  let image b w (γ : rgPeriodLattice T.basis) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  let principal : Matrix _ _ ℂ :=
    fun b w => image b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w))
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
    exact vacuumSiteImage_pullbackPeriod S O j _ _ _ h.1 h.2
  have ht : physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc C :=
    physicalTorusFieldAllocatedCutoffRow_eq_outerBBFProduct D β ξ hT cut G.twist cutoff word L U i a.1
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
  let gauge l := if (slots (es l)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (a.liftedSlot hT u (es l))
    else torusFirstTreesWhiteSiteGauge G.twist (a.liftedSlot hT u (es l))
  have hgn : (∏ l, gauge l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l _ => fieldLocalGauge_ne_zero G.twist _ _)
  have hp : outerBBFProduct tree f.blackVertex f.whiteVertex hist sign alloc principal =
      physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a u := by
    have h := (hx' u).2 j (sign * (∏ l, gauge l)⁻¹) (fun _ => 1)
    change outerBBFProduct tree f.blackVertex f.whiteVertex hist
      ((sign * (∏ l, gauge l)⁻¹) * ∏ l, gauge l * 1) alloc principal =
      outerBBFProduct tree f.blackVertex f.whiteVertex hist
        ((sign * (∏ l, gauge l)⁻¹) * ∏ _ : Fin (firstTreeRoleCount role .external), (1 : ℂ)) _ _ at h
    simp only [mul_one, Finset.prod_const_one, mul_assoc, inv_mul_cancel₀ hgn] at h
    exact h
  rw [ht, ← hp]
  exact vacuumShortLiftChanges_hasSum_of_images tree i.2.2.1.property
    f.blackVertex f.whiteVertex hist sign alloc C image
    (fun b w => (hcov b w).1) (fun b w => (hcov b w).2) u.val.1

/-- A regular field fibre splits its torus and plane trees at the
strict quarter-period cutoff before subtraction. The signed comparison
uses the original absolute planar fibre mass. -/
theorem physicalFieldRegularSplit_hasSum_of_planarMass_and_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (j : Fin 2) (U : Finset (Fin (2*G.modes)))
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {k m : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k G.modes) :
    let plane := physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a
    let row := physicalFieldRegularSplitRow D β ξ hT G cut S O r j U a
    Summable (fun u => ‖plane u‖) →
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a - ∑' u, plane u) := by
  intro plane row hp
  let u₀ := a.shortestLift hT
  let short := a.treeLength hT u₀ < vacuumTreeSystole T / 4
  let A : Set (a.Lifts hT) := {u | a.treeLength hT u < vacuumTreeSystole T / 4}
  let change := physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j U a u₀
  let torus := physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a
  have h := physicalFieldRegularShortTree_hasSum_of_periodization D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂
    S O r j U himage a u₀
  exact splitFibre_hasSum short A u₀ (a.shortLift_iff hT) torus plane change hp
    (fun _ => h.1) (fun _ => h.2)

end TiltedIsing.Impl.RG.Packet3

