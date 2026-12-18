-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordSubwordMass
import Mathlib.Tactic

/-! # Reading the correction bound on the original source positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Extract the zero relative image of the correction envelope. This is
the original labelled source word and retains all its allocations. -/
theorem physicalT3_nativeUV_connectedScalar_le_of_correctionEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ}
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) :
    ‖connectedScalar g U (List.ofFn w)‖ ≤ A * L^(m+1) := by
  let Γ := Fin m → rgPeriodLattice T.basis
  let e (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
  let E γ := allWord_vacuumLengthEquiv (List.length_ofFn (f := vacuumLiftedSourceEdge T w γ))
  let row (u : Γ × BulkVacuumRowIndex (m+1)) := bulkVacuumBBFRow g U (e u.1) (E u.1 u.2)
  obtain ⟨hSum, hMassAll⟩ : Summable (fun u => ‖row u‖) ∧ (∑' u, ‖row u‖) ≤ A * L^(m+1) :=
    allWord_signedVacuum_mass_le_of_planarEnvelope hMass hDom T w
  let incl (j : BulkVacuumRowIndex (m+1)) : Γ × BulkVacuumRowIndex (m+1) := (0,j)
  have hInj : Function.Injective incl := fun _ _ h => congrArg Prod.snd h
  have hSlice := hSum.comp_injective hInj
  have hRead := allWord_vacuumFibre_hasSum g U (e 0) (Nat.succ_pos m) List.length_ofFn
    (row ∘ incl) (fun _ => rfl) hSlice
  have hOrig : e 0 = List.ofFn w := congrArg List.ofFn (vacuumLiftedSourceEdge_zero T w)
  rw [← hOrig, ← hRead.tsum_eq]
  exact (norm_tsum_le_tsum_norm hSlice).trans
    ((tsum_comp_le_tsum_of_inj hSum (fun _ => norm_nonneg _) hInj).trans hMassAll)

end TiltedIsing.Impl.RG.Packet3
