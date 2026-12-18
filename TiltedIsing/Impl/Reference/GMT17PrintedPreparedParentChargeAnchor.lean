-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
import Mathlib.Tactic

/-! # Restoring the charges at either printed cell start -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The odd start exchanges the two charges of each chirality. The even
start leaves the original charge order unchanged. -/
@[expose] def preparedParentAnchorCharge (s : Fin 2) : Equiv.Perm (Fin 4) :=
  if s = 0 then 1 else (Equiv.swap 0 1).trans (Equiv.swap 2 3)

private theorem start_first_phase (s : Fin 2) (γ : Fin 4) :
    fermiPhase γ (chartCellSite (s.castLE (by decide : 2 ≤ 4)) 0) =
      if s = 1 ∧ (γ = 1 ∨ γ = 2) then -1 else 1 := by
  fin_cases s <;> fin_cases γ <;>
    norm_num [fermiPhase, fermiPoint, positionCharacter, chartCellSite, chartCellDisplacement,
      Fin.castLE, Complex.exp_pi_mul_I]

private theorem chargeEntry_start (s : Fin 2) (α γ : Fin 4) :
    chartMajoranaEntry α γ *
      fermiPhase γ (chartCellSite (s.castLE (by decide : 2 ≤ 4)) 0) =
    fermiPhase (chartFirstMajorana (infraredLabelFlavor α))
      (chartCellSite (s.castLE (by decide : 2 ≤ 4)) 0) *
      chartMajoranaEntry (preparedParentAnchorCharge s α) γ := by
  simp_rw [start_first_phase]
  fin_cases s <;> fin_cases α <;> fin_cases γ <;>
    norm_num [chartMajoranaEntry, infraredLabelFlavor, chartFirstMajorana, Fin.castLE,
      preparedParentAnchorCharge, Equiv.swap_apply_def]

private theorem chargeEntry_cell (α γ : Fin 4) (u : Position) :
    chartMajoranaEntry α γ * fermiPhase γ (chartCellDisplacement u) =
      fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) (chartCellDisplacement u) *
        chartMajoranaEntry α γ := by
  by_cases he : (infraredLabelFlavor α).val = γ.val % 2
  · have hlabel : (⟨γ.val % 2, by omega⟩ : Fin 4) =
        chartFirstMajorana (infraredLabelFlavor α) := Fin.ext he.symm
    rw [chartPhase_cellDisplacement γ u, hlabel, mul_comm]
  · simp [chartMajoranaEntry, he]

private theorem chargeEntry_anchor (α γ : Fin 4) (s : Fin 2) (u : Position) :
    chartMajoranaEntry α γ * fermiPhase γ (preparedParentCellAnchorEquiv (s, u)) =
    fermiPhase (chartFirstMajorana (infraredLabelFlavor α))
        (preparedParentCellAnchorEquiv (s, u)) *
      chartMajoranaEntry (preparedParentAnchorCharge s α) γ := by
  let t := chartCellSite (s.castLE (by decide : 2 ≤ 4)) 0
  have hs : preparedParentCellAnchorEquiv (s, u) = chartCellDisplacement u + t := by
    change chartCellSite (s.castLE (by decide : 2 ≤ 4)) u = _
    simp [chartCellSite, chartCellDisplacement, t]
  rw [hs, fermiPhase_add, ← mul_assoc, chargeEntry_cell, mul_assoc, chargeEntry_start,
    fermiPhase_add, mul_assoc]

/-- Translating a resolved printed occurrence to either cell start
permutes its charge and supplies the phase of its first Majorana.
In particular the charge at an odd start is exchanged before it
is tested against the anchored cell packet. -/
theorem preparedParentPhysicalCharge_translate (α : Fin 4) (x : Position)
    (s : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (s, u)
    printedFieldTranslate t (preparedParentPhysicalCharge α x) =
      fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t •
        preparedParentPhysicalCharge (preparedParentAnchorCharge s α) (x + t) := by
  intro t
  simp only [preparedParentPhysicalCharge, map_sum, map_smul, printedFieldTranslate_at,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun γ _ =>
    congrArg (fun a : ℂ => a • planeFieldAt (x + t, γ)) (chargeEntry_anchor α γ s u)

end TiltedIsing.Impl.Reference.GMT17Printed
