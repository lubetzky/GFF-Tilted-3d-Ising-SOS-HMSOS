-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityFromSignedRowsOn
public import TiltedIsing.Impl.RG.DensitySelectedCalibrationS8
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # Use the selected initial calibration in the stopped density statement -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge TiltedIsing.Impl.Reference.Packet7R1

/-- The initial calibration supplies the shell-zero clause of
the stopped density statement. The remaining physical input is the signed
running residual on the same selected trajectory. -/
theorem packet8_atomicDensityOn_of_selectedCalibration_and_signedDefect
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) {Kref Kphys : ℝ}
    (hKref : 0 < Kref) (hReference : Packet8AtomicReferenceDensityEstimatesOn P Kref)
    (hCalibration : P.hRun.selection.InitialDensityCalibration)
    (hResidual : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let g := J.inverse T.quarticLimit
      ∀ r ω j, ‖packet8DensityDefect T g r ω j‖ ≤ Kphys * d * decay (1 / 16)^j)) :
    ∃ C : ℝ, 0 < C ∧ Packet8AtomicDensityOn P C := by
  obtain ⟨B, hB, hAt⟩ := hCalibration
  obtain ⟨cut, hCal⟩ := along_stopped P.hRun hAt
  apply packet8_atomicDensityOn_of_signedRows P hQuartic hKref hReference (Kphys := max B Kphys)
  unfold Packet8AtomicPhysicalDensityDefectOn
  filter_upwards [hResidual, eventually_ge_atTop cut] with β₀ hResidual hCut
  intro hbase β hβ hb x y hx T d g r ω
  have hInit := hCal β₀ hCut β hβ hb x y hx r ω
  have hd : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    by_contra! h
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hB h)) ((norm_nonneg _).trans hInit)
  refine ⟨fun j => (hResidual hbase β hβ hb x y hx r ω j).trans ?_,
    hInit.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hd)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hd)
    (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.RG.Weak51
