-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedDegree
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget

/-! # The cutoff-zero compensator supplies its own root and history reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical ENNReal

local instance uvResidualRootReservesOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- At primitive order zero the finite local compensator alone pays the
absolute joint root mass and the individual original masked histories.
The smallness and degree reserves are the same ones used for the
interacting planar windows. -/
theorem physicalT3_uvPlanarResidual_rootReserves_of_shellControl
    (O : AdaptedInfraredCutoffData) (y : PhysicalChartParameter)
    (a c : {x : ℝ // 0 < x}) {κ ρ Ci Cg Cp x : ℝ} (hρ : 0 < ρ)
    (hx : 0 ≤ x)
    (hBudget : (6 * ρ ^ 2 + ρ ^ 4) * ‖y‖ ≤ x)
    (hSmall : (Ci / Cg) * x ≤ 1) :
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y)
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => J.value) Fin.elim0 κ ρ (r/2) u.1 u.2) ∧
    ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n+1))
      (α : Fin d.external → JetLeg) (z : Fin d.external → Pt),
      Summable (fun u => ‖correctionRetainedHistoryRow d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (fun _ => J.value)) α z u‖) := by
  intro r g J control hPoint hSpatial hr hUnary hReserve
  let w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ _ => 0
  let U : SourceWord → Raw := fun e => match e with
    | [] => J.value
    | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
  have hScale : r = O.shell.dStar.val := by simp [r, infraredScale]
  have hNorm : J.normAt κ ρ r ≤ ENNReal.ofReal x := by
    have h := vacuumPlanarCompensatedEnvelope_normAt_le_of_ordinaryBudget
      (JetKernel.zero O.shell.p) y (κ := κ) (ρ := ρ) O.shell.dStar.property
      (le_refl ‖y‖) (d := 0) (by simp) (by norm_num)
    dsimp only at h
    rw [vacuumPlanarCompensatedEnvelope_normAt _ _ _ _ _ O.shell.dStar.property.le] at h
    rw [JetKernel.zero_normAt, zero_add, zero_add] at h
    rw [hScale]
    exact h.trans (ENNReal.ofReal_le_ofReal hBudget)
  have hFin : J.FiniteAt κ ρ r := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hSmall' : (Ci / Cg) * (J.normAt κ ρ r).toReal / 2 < 1 := by
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rw [ENNReal.toReal_ofReal hx] at hn
    have hh := mul_le_mul_of_nonneg_left hn (div_nonneg control.line_pos.le control.gram_pos.le)
    linarith only [hh.trans hSmall]
  have hz : firstBulkSourceMarkedNorm w a c 1 ≤ 0 := by simp [w, firstBulkSourceMarkedNorm]
  have hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g U Fin.elim0 κ ρ (r/2) u.1 u.2) :=
    (vacuumPlanar_ordinaryCorrectionSectorRoots_total_le_of_outerBudgets O J w
      (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hPoint
      hSpatial hr hFin hUnary hReserve hSmall').1
  constructor
  · refine hMass.congr ?_
    rintro ⟨z,i⟩
    have hempty {m : ℕ} (owner : Fin ([] : SourceWord).length → Fin m) (j : Fin m) :
        subword [] owner j = [] := by simp [subword, List.ofFn_zero]
    simp only [vacuumPlanarCorrectionSectorRoot, List.ofFn_zero]
    rcases i with _ | (d | ⟨m,d⟩) <;>
      simp only [vacuumPlanarCorrectionRootEnvelope, vacuumPlanarAllocatedCorrectionEnvelope, hempty, U]
  · intro n d α z
    exact vacuumPlanar_correctionHistory_summable_of_outerBudgets O J w
      (fun _ _ _ => rfl) a c 1 (by norm_num) 0 (by simp) hz hρ control hPoint hSpatial hr hFin
      [] d (fun j => j.elim0) α z

end TiltedIsing.Impl.RG.Packet3
