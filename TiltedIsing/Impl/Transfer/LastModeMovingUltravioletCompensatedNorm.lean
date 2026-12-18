-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCompensationLocalize
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNorm
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # The ultraviolet error of the compensated input at the physical outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- On the physical outer chart, subtracting the periodized interaction
with its affine compensation cancels the same compensation in the finite
ultraviolet seed (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_compensatedOuterChartNorm_of_ultravioletError
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (θ : AddChar HexCoord ℂ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ) (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (a i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ (infraredLabelFlavor (a i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    let bulk := coefficientRgCompensatedInitialInteraction V P.s0.val P.y
    ∀ (hτ : ∀ v z, ‖τ v z‖ = 1) (hphase : ∀ n a i z, ‖phase n a i z‖ = 1)
      (hBulk : bulk.FiniteAt κ ρ s),
    let rows := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c))
    let hfin := lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x c
    let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin
    let proj := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
    let input := proj (U + lastMode_compensatingChart Γ τ κ ρ s P)
    ENNReal.ofReal ‖input - bulk.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk‖ =
      finiteVolumeJetRowNorm Γ (fun n α z =>
        finiteVolumeBBFAlternatingRow Γ τ (rows n) α z -
          V.periodizedRelativeRow Γ (n + 1) α (phase n α) z) κ ρ s := by
  intro τ phase bulk hτ hphase hBulk rows hfin U proj input
  let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
  have hJ : J.FiniteAt κ ρ s := (JetKernel.localize_isOnsite p P.s0.val
    (coefficientRgCompensatingJet P.y)).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt p P.s0.val _) κ ρ s
  have hcomp : proj (lastMode_compensatingChart Γ τ κ ρ s P) =
      J.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hJ :=
    lastMode_alternatingCompensatingChart_eq_localizedPeriodization Γ τ hτ κ ρ s hκ hρ hs p P hphase
  have hAdd := witnessLastMode_periodizedChart_add V J Γ phase hphase κ ρ s hκ hρ hs
    hV hJ hBulk
  have hcancel : input - bulk.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk =
      proj U - V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV := by
    change proj (U + _) - (V.add J).periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk = _
    rw [map_add, hcomp, hAdd]
    abel
  rw [hcancel]
  exact lastMode_ultravioletChartNorm_sub_periodized Γ p τ hτ κ ρ s hκ hρ hs b x c V hV hphase

set_option backward.isDefEq.respectTransparency false in
/-- The moving compensation cancels from the ultraviolet norm error at
the physical outer scale. The planar endpoint is required to be the
same moving interaction plus the localized compensating jet, as in
the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. Thus the bound for the reflected ultraviolet rows
applies to the compensated input at the bare annulus (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.compensatedOuterChartNorm_of_ultravioletError
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (θ : AddChar HexCoord ℂ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → HexCoord ⧸ Γ)
    (c : Finset (Fin (2 * d)) → ℂ) (V : JetKernel M.infrared.shell.p) :
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist p θ
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (a i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ (infraredLabelFlavor (a i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then M.physical.y.1 else star M.physical.y.1
        slope := fun ω a =>
          let v := if a = 0 then M.physical.y.2.1 else M.physical.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    M.bulk.initialInteraction = V.add (JetKernel.localize p s coeff) →
    ∀ (hτ : ∀ v z, ‖τ v z‖ = 1) (hphase : ∀ n a i z, ‖phase n a i z‖ = 1)
      (hV : V.FiniteAt κ ρ s) (hBulk : M.bulk.initialInteraction.FiniteAt κ ρ s),
    let rows := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c))
    let hfin := lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x c
    let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin
    let proj := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
    let input := proj (U + lastMode_compensatingChart Γ τ κ ρ s M.physical)
    let bulk := M.bulk.initialInteraction.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hBulk
    ENNReal.ofReal ‖input - bulk‖ =
      finiteVolumeJetRowNorm Γ (fun n α z =>
        finiteVolumeBBFAlternatingRow Γ τ (rows n) α z -
          V.periodizedRelativeRow Γ (n + 1) α (phase n α) z) κ ρ s := by
  intro p s hs τ phase coeff hExact hτ hphase hV hBulk rows hfin U proj input bulk
  let K (i : Fin 2 × Option (Fin 2)) :=
    jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
      (lastMode_compensatingJetCoefficient M.physical i.1 i.2)
  have hK (i) : (K i).FiniteAt κ ρ s := by
    apply (jetLocalQuadratic_isOnsite p i.1 _ _).finiteAt_of_degree_bound 2
    intro n hn a z
    simp only [K, jetLocalQuadratic, JetKernel.onsite, dite_eq_right (Nat.ne_of_gt hn)]
  have hcomp : JetKernel.finSum K = JetKernel.localize p s coeff := by
    have he := lastMode_compensatingOnsiteKernel_eq_localize M.physical p
    rw [← M.outer_scale_eq] at he
    exact he
  have hB : (JetKernel.finSum K).FiniteAt κ ρ s := by
    rw [hcomp]
    exact JetKernel.localize_finiteAt p κ ρ s coeff
  have hv := M.compensatedOuterError_eq_of_bulkEndpoint Γ θ κ ρ hκ hρ U V
    hτ hphase hK hB hV hBulk (by rw [hcomp]; exact hExact)
  change input - bulk = proj U - V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV at hv
  rw [hv]
  exact lastMode_ultravioletChartNorm_sub_periodized Γ p τ hτ κ ρ s hκ hρ hs b x c V hV hphase

end TiltedIsing.Impl.Transfer
