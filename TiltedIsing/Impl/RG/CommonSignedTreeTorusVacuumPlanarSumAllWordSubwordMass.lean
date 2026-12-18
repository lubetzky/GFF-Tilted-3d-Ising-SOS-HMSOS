-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordExhaustion

/-! # Absolute native vacuum mass at an arbitrary fixed nonempty subword -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- Each physical subword may be placed at the principal image of its own
word. This gives absolute mass at the literal sites including lifted
subwords whose first source need not be the first source of the full word. -/
theorem allWord_vacuumRows_summable_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ}
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) (e : SourceWord) (he : e ≠ []) :
    Summable (fun i => ‖bulkVacuumBBFRow g U e i‖) := by
  cases e with
  | nil => exact (he rfl).elim
  | cons a w =>
    let m := w.length
    let word : Fin (m+1) → CoefficientRgEdge := (a::w).get
    let Γ := Fin m → rgPeriodLattice T.basis
    let lifts (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T word γ)
    let E := allWord_vacuumLengthEquiv (List.length_ofFn (f := vacuumLiftedSourceEdge T word (0 : Γ)))
    have h := (allWord_signedVacuum_mass_le_of_planarEnvelope hMass hDom T word).1
    have h₀ := h.comp_injective (i := fun j : BulkVacuumRowIndex (m+1) => ((0 : Γ),j))
      (fun _ _ h => congrArg Prod.snd h)
    have hs : Summable (fun i => ‖bulkVacuumBBFRow g U (lifts 0) i‖) := by
      apply E.summable_iff.mp
      exact h₀.congr fun i => by rcases i with ⟨r,d,owner,h⟩; rfl
    have hl : lifts 0 = a::w := by
      unfold lifts
      rw [vacuumLiftedSourceEdge_zero]
      exact List.ofFn_get _
    exact (congrArg (fun e => Summable (fun i => ‖bulkVacuumBBFRow g U e i‖)) hl).mp hs

end TiltedIsing.Impl.RG.Packet3

