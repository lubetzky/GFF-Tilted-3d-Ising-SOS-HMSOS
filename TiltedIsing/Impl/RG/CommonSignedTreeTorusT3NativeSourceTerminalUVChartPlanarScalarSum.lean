-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarScalarOrder

/-! # Signed covariance telescope against the original planar scalar -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Bind the existing periodized signed marks to the original planar
factor on the matched occurrence slots. -/
theorem physicalFieldRegularScalar_hasSum_originalPlane_of_slots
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
    (a : PhysicalFieldRegularAllocatedHistory D T word k n) (u : a.Lifts hT)
    (U : VacuumPlanarTuple T (Subtype.val ∘ word) a.1)
    (hU : U = (a.planarLiftEquiv hT u).val.val) :
    let N := physicalTorusOuterWords a.outer.1
    let P := vacuumBarePlanarWords U.val.1
    let X := firstTreeInputWordFamily N
    let Y := firstTreeInputWordFamily P
    let L := firstTreeInputSlotLabel N
    let Lp := firstTreeInputSlotLabel P
    let rN := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let hr := a.outer.2.1.property
    ∀ (h : UVPlaneFastTupleHistory U.val.1)
      (F : Fin (Fintype.card (FirstTreeInputSlot N)) ≃ Fin (Fintype.card (FirstTreeInputSlot P))),
      let rP := firstTreeChoiceRole (fun j => !(Lp j).2) h.1.val
      let hp := h.1.property
      ∀ (B W : Fin (firstTreeRoleCount rN .fastBlack) ≃ Fin (firstTreeRoleCount rP .fastBlack))
        (A : Fin (firstTreeRoleCount rN .external) ≃ Fin (firstTreeRoleCount rP .external)),
      (∀ j, F (firstTreeRoleBlackSlot rN hr j) = firstTreeRoleBlackSlot rP hp (B j)) →
      (∀ j, F (firstTreeRoleWhiteSlot rN hr j) = firstTreeRoleWhiteSlot rP hp (W j)) →
      (∀ j, F (firstTreeRoleExternalSlot rN hr j) = firstTreeRoleExternalSlot rP hp (A j)) →
      (∀ j, Y.owner (F j) = X.owner j ∧ (Lp (F j)).1 = a.liftedSlot hT u j) →
      (∀ {q n : ℕ} (e : Fin (q+q+n) ≃ Fin (Fintype.card (FirstTreeInputSlot N)))
        (f : Fin (q+q+n) ≃ Fin (Fintype.card (FirstTreeInputSlot P))),
        (firstTreeOccurrenceRelabel X e).wickSign = (Equiv.Perm.sign (e.trans (F.trans f.symm)) : ℂ) *
          (firstTreeOccurrenceRelabel Y f).wickSign) →
      h.2.1.val = a.outer.2.2.1.val →
      contractionHistoryBlack h.2.2.val = (contractionHistoryBlack a.outer.2.2.2.1.val).map B →
      contractionHistoryWhite h.2.2.val = (contractionHistoryWhite a.outer.2.2.2.1.val).map W →
      let hn := (Fintype.card_fin _).symm.trans ((Fintype.card_congr A).trans (Fintype.card_fin _))
      let f := firstTreeOccurrenceRelabel X (firstTreeBalancedRoleEnum rN hr)
      let es := firstTreeRoleExternalSlot rN hr
      let gauge l := if (L (es l)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (a.liftedSlot hT u (es l))
        else torusFirstTreesWhiteSiteGauge G.twist (a.liftedSlot hT u (es l))
      let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign a.outer.2.2.2.1.val : ℂ) * ∏ l, gauge l
      let row := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign a u
      let cutoff := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
      Summable (fun c => ‖row c‖) ∧ HasSum row
        (physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist cutoff word a.outer a.1 *
          (∏ l, gauge l) - (Equiv.Perm.sign (A.trans (finCongr hn.symm)) : ℂ) *
          physicalFieldBarePlanarBBFFactor D β ξ cut.cutoff.weights G S O (r := k) (m := m)
            (Subtype.val ∘ word) a.1 U h) := by
  subst U
  intro N P X Y L Lp rN hr h F rP hp B W A hB hW hA hF hWick hTree hBlack hWhite
    hn f es gauge sign row cutoff
  have hScalar := physicalFieldRegularPlanarScalar_eq_original_of_slots D β ξ hT G S O cut.cutoff.weights
    a u h F B W A hB hW hA hF hWick hTree hBlack hWhite
  obtain ⟨hAbs, hSum⟩ := physicalFieldRegularScalar_hasSum_of_periodization
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage a u
  refine ⟨hAbs, ?_⟩
  rw [← hScalar]
  exact hSum

end TiltedIsing.Impl.RG.Packet3
