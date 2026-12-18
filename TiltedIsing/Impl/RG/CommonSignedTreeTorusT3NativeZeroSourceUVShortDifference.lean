-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortReindex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortRootMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # The short rooted UV order’s signed error on the original torus histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

noncomputable section

/-- A short original history pays its rooted torus-to-planar difference
with the selected-line and cofactor changes at the same reference lift.
The translated planar row has the same divisor under the signed
history correspondence. -/
theorem physicalT3_nativeUVShortRootedDifference_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (p : PhysicalT3NativeUVRegularTorusTuple F T k)
    (ref : Fin (k+1) → RGPlanarPattern)
    (hproj : ∀ v, torusFirstStepPlanarPatternProjection T (ref v) = some (p.val v))
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (ref v)) : Set HexCoord)) :
    let Γ := rgPeriodLattice T.basis
    let input (v : Fin (k+1)) : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) :=
      .inl (p.val v)
    let word := physicalTorusOuterWords input
    let label := firstTreeInputSlotLabel word
    let slot := firstTreeInputSlotEnum word
    let cells := witnessFirstStepVacuumCells ⟨k, input⟩
    (0 : HexCoord ⧸ Γ) ∈ cells →
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    (∀ a b (x y : HexCoord),
      (x : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T a →
      (y : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T b →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 x y γ‖) ∧
        HasSum (physicalVacuumNativeSiteImage S O 0 x y) (C a b)) →
    ∀ (h : VacuumTorusTupleHistory input)
      (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ l, (x l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ rgPlanarPatternSupportFinset (ref (slot l).1)) →
    ∀ u : Fin (k+1) → Γ,
      let torus := physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ ⟨input,h⟩
      let P' v := lastModeUVTranslateInput (u v).val (.inl (ref v))
      let x' l := x l + (u (slot l).1).val
      let planar := physicalT3NativeUVPrincipalHistoryRow F β ξ cut.cutoff.weights
        (physicalVacuumNativeLatticeRow S.family S.member O 0) P' h x'
      ‖torus / (cells.card : ℂ) - planar / (cells.card : ℂ)‖ ≤
        physicalT3NativeUVShortChangeMass F β ξ hT G S O cut r ⟨input,h⟩ x u := by
  intro Γ input word label slot cells hRoot C hImage h x hx u torus P' x' planar
  have hProj v := (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mp (hproj v)
  choose hi hπ using hProj
  have hπ' (v : Fin (k+1)) : (input v).map id Subtype.val =
    TorusFirstTreesPlanarInput.project T (.inl (ref v)) (hi v) :=
    congrArg Sum.inl (hπ v).symm
  have hSmall (v : Fin (k+1)) :
      (rgTorusPatternSize (torusFirstTreesInputPattern (input v)) : ℝ) < F.cstar * (T.scale : ℝ) :=
    (p.property v).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hChanges := physicalT3_nativeUVShortHistory_hasSum_of_periodization
    F β hβ ξ hξ hT G hy S O cut r ⟨input,h⟩ ref hi hchart hπ' hSmall hImage x hx u
  dsimp only at hChanges
  have hDiff : ‖torus - planar‖ ≤
      physicalT3NativeUVShortChangeMass F β ξ hT G S O cut r ⟨input,h⟩ x u := by
    rw [← hChanges.2.tsum_eq]
    exact norm_tsum_le_tsum_norm hChanges.1
  have hCard : 1 ≤ (cells.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,hRoot⟩
  rw [← sub_div, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) hCard).trans hDiff

end

end TiltedIsing.Impl.RG.Packet3
