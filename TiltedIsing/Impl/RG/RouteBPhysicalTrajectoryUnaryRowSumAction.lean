-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryAction

/-! # The unary row-sum action on the kept trajectory

The variant of `RouteBKeptUnaryRowSumActionStatement` whose extra hypotheses are the threshold of
`routeB_unaryAction_core` and the two trajectory inputs `RouteBKeptRawCutPriceOne` and
`RouteBKeptWeightedRawCutMassOne` at the cap. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The unary row-sum action, with the named trajectory inputs. -/
@[expose] def RouteBKeptUnaryRowSumActionStatementWithInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
    κ ≤ (routeB_unaryAction_core P).choose → 1 ≤ cap → M ≤ cap →
    ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
    ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2 →
    RouteBKeptRawCutPriceOne (packet7C3SelectedChart P i) g j cap (T.plane j) →
    RouteBKeptWeightedRawCutMassOne (packet7C3SelectedChart P i) g j cap (T.plane j) →
    RouteBKeptInputActivity κ ρ j M (T.plane j) →
    RouteBKeptRowMass (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) →
    RouteBRowSumAction (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1))

theorem routeB_unaryRowSumAction_withInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    RouteBKeptUnaryRowSumActionStatementWithInputs P := by
  intro i g κ κ' ρ B cap a T j M hκ hcap hM hz hz1 hPrice hW hAct hRow V hV
  obtain ⟨hκpos, -, hρ, -⟩ := T.rows j
  intro f n hn hfe hf2 hnM co α μ hμ _
  have hn1 : n = 1 := hn
  subst hn1
  have hM1 : 1 ≤ M := hnM
  have hf : 0 < f := by omega
  have hP : RouteBKeptRawCutPriceOne (packet7C3SelectedChart P i) g j M (T.plane j) :=
    fun hf col _ => hPrice hf col hcap
  have hW' := hW hcap
  have key := (routeB_unaryAction_core P).choose_spec.2 i g j κ ρ M hκpos.le hκ hρ hM1 hz hz1
    (T.plane j) V (T.plane (j+1)) (T.unary j co) co hf α μ hμ
    (fun β => T.unary_diagonal hcap j ⟨f, β, co⟩) (T.unary_signed j co) hP hW' hAct
    (fun β => hRow hf rfl hnM β co) (fun β E hE => hV hf rfl hnM β co E hE)
  rw [key, preparedUnaryAction_eq]

/-- The colour glue in source degree one on the kept trajectory, with the named trajectory inputs
and the thresholds of the unary core and of the leaf half. -/
theorem routeB_colourGlueOn_unary_withInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ)
    (hκ : κ ≤ (routeB_unaryAction_core P).choose)
    (hκI : κ ≤ (routeB_colourGlueOn_of_rowSumAction P).choose)
    (hcap : 1 ≤ cap) (hM : M ≤ cap)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    (hz1 : ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2)
    (hPrice : RouteBKeptRawCutPriceOne (packet7C3SelectedChart P i) g j cap (T.plane j))
    (hW : RouteBKeptWeightedRawCutMassOne (packet7C3SelectedChart P i) g j cap (T.plane j))
    (hAct : RouteBKeptInputActivity κ ρ j M (T.plane j))
    (hRow : RouteBKeptRowMass (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j)) :
    RouteBColourGlueOn (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1)) := by
  obtain ⟨hκpos, -, hρ, -⟩ := T.rows j
  exact (routeB_colourGlueOn_of_rowSumAction P).choose_spec.2 i g κ ρ j M _ _ _ hκpos.le hκI hρ hz
    hAct hRow (routeB_unaryRowSumAction_withInputs P i g κ κ' ρ B cap a T j M hκ hcap hM hz hz1
      hPrice hW hAct hRow)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
