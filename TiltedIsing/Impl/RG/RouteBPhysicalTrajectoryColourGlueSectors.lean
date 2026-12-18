-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueMarked

/-! # The remaining sector actions of the colour glue (statements) and the assembly

`RouteBKeptUnaryRowSumActionStatement` and `RouteBKeptOrdinaryRowSumActionStatement` are the two
open bridges (source degrees `1` and `0`).  They are stated, not proved.  The assembly
`routeB_colourGlueAt_of_sectorActions` is proved from the three row-sum actions. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Open bridge, source degree `1`: from the kept `unary_signed`/`unary_diagonal`. -/
@[expose] def RouteBKeptUnaryRowSumActionStatement
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
    κ ≤ κ₀ → 1 ≤ cap → M ≤ cap → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
    ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2 →
    RouteBKeptInputActivity κ ρ j M (T.plane j) →
    RouteBKeptRowMass (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) →
    RouteBRowSumAction (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1))

/-- Open bridge, source degree `0`: from `RouteBKeptOrdinaryStep`. -/
@[expose] def RouteBKeptOrdinaryRowSumActionStatement
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ)
    (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
    κ ≤ κ₀ → M ≤ cap → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
    ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2 →
    RouteBKeptInputActivity κ ρ j M (T.plane j) →
    RouteBKeptRowMass (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) →
    RouteBRowSumAction (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1))

theorem routeBKeptRowMass_mono {S S' : ℕ → Prop} (h : ∀ n, S' n → S n)
    {D : AdaptedInfraredCutoffData} {g : ℝ} {j M : ℕ} {U : SelectedPlaneWords}
    (hS : RouteBKeptRowMass S D g j M U) : RouteBKeptRowMass S' D g j M U :=
  fun hf hn hnM β col => hS hf (h _ hn) hnM β col

/-- The colour glue on the kept trajectory from the two open bridges, the marked sector and the
named trajectory inputs. -/
theorem routeB_colourGlueAt_of_sectorActions
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (h1 : RouteBKeptUnaryRowSumActionStatement P)
    (h0 : RouteBKeptOrdinaryRowSumActionStatement P) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
      (a : Fin 3 → Bool → ℂ)
      (T : RouteBKeptTrajectory (packet7C3SelectedChart P i) g κ κ' ρ B cap a) (j M : ℕ),
      κ ≤ κ₀ → 1 ≤ cap → M ≤ cap → ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
      ‖nativeStepRatio (packet7C3SelectedChart P i) g (j+1)‖ ≤ 1/2 →
      RouteBKeptRawCutPrice (packet7C3SelectedChart P i) g j cap (T.plane j) →
      RouteBKeptInputActivity κ ρ j cap (T.plane j) →
      RouteBKeptRowMass (2 ≤ ·) (packet7C3SelectedChart P i) g j cap (T.plane j) →
      RouteBKeptRowMass (· < 2) (packet7C3SelectedChart P i) g j cap (T.plane j) →
      RouteBColourGlueAt (packet7C3SelectedChart P i) g j M (T.plane j) (T.plane (j+1)) := by
  obtain ⟨κ2,hκ2,H2⟩ := routeB_colourGlue_ge_two P
  obtain ⟨κ1,hκ1,H1⟩ := h1
  obtain ⟨κ0,hκ0,H0⟩ := h0
  obtain ⟨κI,hκI,HI⟩ := routeB_colourGlueOn_of_rowSumAction P
  refine ⟨min κ2 (min κ1 (min κ0 κI)), lt_min hκ2 (lt_min hκ1 (lt_min hκ0 hκI)), ?_⟩
  intro i g κ κ' ρ B cap a T j M hκ hcap hM hz hz1 hPrice' hAct' hRow2' hRow01'
  have hAct : RouteBKeptInputActivity κ ρ j M (T.plane j) := routeBKeptInputActivity_mono hM hAct'
  have hPrice : RouteBKeptRawCutPrice (packet7C3SelectedChart P i) g j M (T.plane j) :=
    fun hf col hn β => hPrice' hf col (hn.trans hM) β
  simp only [le_min_iff] at hκ
  obtain ⟨hκ2',hκ1',hκ0',hκI'⟩ := hκ
  obtain ⟨hκpos,-,hρ,-⟩ := T.rows j
  have hR0 : RouteBKeptRowMass (· = 0) (packet7C3SelectedChart P i) g j M (T.plane j) :=
    fun hf hS hn β col => hRow01' hf (by omega) (hn.trans hM) β col
  have hR1 : RouteBKeptRowMass (· = 1) (packet7C3SelectedChart P i) g j M (T.plane j) :=
    fun hf hS hn β col => hRow01' hf (by omega) (hn.trans hM) β col
  have hR2 : RouteBKeptRowMass (2 ≤ ·) (packet7C3SelectedChart P i) g j M (T.plane j) :=
    fun hf hS hn β col => hRow2' hf hS (hn.trans hM) β col
  refine routeBColourGlue_of_sectors _ g j M _ _ ?_ ?_ ?_
  · exact HI i g κ ρ j M _ _ _ hκpos.le hκI' hρ hz hAct hR0
      (H0 i g κ κ' ρ B cap a T j M hκ0' hM hz hz1 hAct hR0)
  · exact HI i g κ ρ j M _ _ _ hκpos.le hκI' hρ hz hAct hR1
      (H1 i g κ κ' ρ B cap a T j M hκ1' hcap hM hz hz1 hAct hR1)
  · exact H2 i g κ κ' ρ B cap a T j M hκ2' hM hz hPrice hAct hR2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
