-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryAction
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowSumAction
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs

/-! # Assembly of the colour glue and of the calibration order comparison on the kept trajectory

`routeB_colourGlue_ge_two_of_thresholds` is `routeB_colourGlue_ge_two` with the two unnamed
thresholds replaced by named hypotheses. `routeB_keptGlueOn_of_finalInputs` assembles
`RouteBKeptPhysicalGlueOn` from `RouteBKeptPhysicalLogOrdersWithFinalInputsOn` and the three sector
fields, and `routeB_calibrationOrderComparison_onShortLag_of_approvedInputs` is the final target
from the four inputs. -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- The colour glue at source degrees `n ≥ 2`, with the two thresholds named. -/
theorem routeB_colourGlue_ge_two_of_thresholds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ)
    (hκs : κ ≤ (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose)
    (hκI : κ ≤ (routeB_colourGlueOn_of_rowSumAction P).choose)
    (hMcap : M ≤ cap) (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    (hPrice : RouteBKeptRawCutPrice (packet7C3SelectedChart P i) g j M (T.plane j))
    (hAct : RouteBKeptInputActivity κ ρ j M (T.plane j))
    (hRow : RouteBKeptRowMass (2 ≤ ·) (packet7C3SelectedChart P i) g j M (T.plane j)) :
    RouteBColourGlueOn (2 ≤ ·) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1)) := by
  classical
  have Hs := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose_spec.2
  have HI := (routeB_colourGlueOn_of_rowSumAction P).choose_spec.2
  obtain ⟨hκpos,-,hρ,-⟩ := T.rows j
  refine HI i g κ ρ j M _ _ _ hκpos.le hκI hρ hz hAct hRow ?_
  intro V hV f n hn he hf hnM co α μ hμ hband
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have hfp : 0 < f := by omega
  have hlt : k + 2 < cap + 1 := by omega
  let Yt : SelectedPlaneWords := fun f' m' β c' =>
    if h : m' = k + 2 then
      (by subst h; exact T.marked j ⟨k+2,hlt⟩ co ⟨f',β,c'⟩)
    else 0
  have hYt (β : ReceiverLegs f) : T.plane (j+1) f (k+2) β co = Yt f (k+2) β co := by
    simpa only [Yt, dif_pos] using T.marked_diagonal j ⟨k+2,hlt⟩ (by simp) ⟨f,β,co⟩
  rw [receiverAction_congr_table _ _ Yt co hYt]
  refine Hs i g j κ ρ M k hκpos.le hκs hρ
    hnM hz hfp (T.plane j) Yt V co α μ hμ (hPrice (f := f) hfp co hnM) ?_ hAct ?_ ?_
  · have e : (fun q : SectorWord (k+2) => Yt q.1 (k+2) q.2.1 q.2.2) =
        T.marked j ⟨k+2,hlt⟩ co := by
      funext q
      simp only [Yt, dite_true]
    rw [e]
    exact T.marked_signed j ⟨k+2,hlt⟩ (by simp) co
  · exact fun β => hRow hfp hn hnM β co
  · exact fun β E hE => hV hfp hn hnM β co E hE

/-- The row mass at the cap gives the row mass at every smaller cap. -/
theorem routeBKeptRowMass_mono_cap {S : ℕ → Prop} {D : AdaptedInfraredCutoffData} {g : ℝ}
    {j M M' : ℕ} {U : SelectedPlaneWords} (hM : M ≤ M')
    (h : RouteBKeptRowMass S D g j M' U) : RouteBKeptRowMass S D g j M U :=
  fun hf hS hn β col => h hf hS (hn.trans hM) β col

/-- `RouteBKeptPhysicalGlueOn` from the final-inputs kept trajectory. -/
theorem routeB_keptGlueOn_of_finalInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (κ κ' ρ B : ℝ) (h : RouteBKeptPhysicalLogOrdersWithFinalInputsOn P d Z κ κ' ρ B) :
    RouteBKeptPhysicalGlueOn P d Z κ κ' ρ B := by
  intro i g hg cap hcap D
  obtain ⟨T,hSeed,hκS,-,-,hκU,hκG,hκR,hκL,hOcc,hLow,hOne,hIn,hPr,hMarked⟩ := h i g hg cap hcap
  refine ⟨T,hSeed,hMarked,?_⟩
  intro M hM hz j
  obtain ⟨hκpos,-,hρ,-⟩ := T.rows j
  obtain ⟨hW1,-,hWOrd,hNeu,hCS,-⟩ := hIn j
  have hAct : RouteBKeptInputActivity κ ρ j M (T.plane j) :=
    routeBKeptInputActivity_mono hM (hPr j 0 (by omega)).1
  have hR0 : RouteBKeptRowMass (· = 0) D g j M (T.plane j) :=
    routeBKeptRowMass_mono_cap hM (routeBKeptRowMass_mono (S := (· < 2)) (S' := (· = 0)) (fun n hn => by omega) (hLow j))
  have hR1 : RouteBKeptRowMass (· = 1) D g j M (T.plane j) :=
    routeBKeptRowMass_mono_cap hM (routeBKeptRowMass_mono (S := (· < 2)) (S' := (· = 1)) (fun n hn => by omega) (hLow j))
  have hR2 : RouteBKeptRowMass (2 ≤ ·) D g j M (T.plane j) := by
    intro f n hf hn hnM β col
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
    exact (hPr j k (by omega)).2 hf col |>.2 β
  have hPrice : RouteBKeptRawCutPrice (packet7C3SelectedChart P i) g j M (T.plane j) := by
    intro n f hf col hn
    exact fun β => ((hPr j n (by omega)).2 hf col).1 β
  refine routeBColourGlue_of_sectors _ g j M _ _ ?_ ?_ ?_
  · exact routeB_colourGlueOn_ordinary_withInputs P i g κ κ' ρ B cap _ T j M hκR hκL hκG hM
      (hz j) (hz (j+1)) (hOcc j) hWOrd hNeu hCS hAct hR0
  · exact routeB_colourGlueOn_unary_withInputs P i g κ κ' ρ B cap _ T j M hκU hκG
      (by omega) hM (hz j) (hz (j+1)) (hOne j) hW1 hAct hR1
  · exact routeB_colourGlue_ge_two_of_thresholds P i g κ κ' ρ B cap _ T j M hκS hκG hM (hz j)
      hPrice hAct hR2

/-- The calibration order comparison on the member chosen by the ShortLag construction, from the
four inputs. The member, the disc, the cutoff-free ratio history and the physical
orders are produced together. -/
theorem routeB_calibrationOrderComparison_onShortLag_of_approvedInputs
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧
      ∃ hPhysical : RouteBPhysicalLogOrdersOn sel.P d Z,
        RouteBCalibrationOrderComparisonOnMember sel.P d Z hPhysical := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,hFinal⟩ :=
    routeB_keptTrajectory_withFinalInputs_on_shortLag hBulk hL hksw hPrinted F hF D₀
  have hPhysical : RouteBPhysicalLogOrdersOn sel.P d Z := by
    intro i g hg D j m hm
    obtain ⟨T,-,-,-,-,-,-,-,-,-,-,-,-,-,hMarked⟩ := hFinal i g hg (max 2 m) (le_max_left _ _)
    exact ⟨_,_,(hMarked j m hm (le_max_right _ _)).2.2⟩
  exact ⟨d,hd,Z,hPeriod,hPhysical,routeB_calibrationOrderComparisonOnMember_of_keptGlue sel.P d Z
    κ κ' ρ B (routeB_keptGlueOn_of_finalInputs sel.P d Z κ κ' ρ B hFinal) hPhysical⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
