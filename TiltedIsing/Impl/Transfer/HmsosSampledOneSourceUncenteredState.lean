-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredRemainderSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingState

/-! # Weighted states of the signed uncentered branches -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum the normalized outgoing branch series in the weighted state
space. Its coordinates are the exact signed series over arity,
marked slot, complete degrees, retained selections and colors
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceUncenteredBranchState_of_seriesMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel) :
    let Q (z : HmsosSampledSourceBranchIndex) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
    let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U
    Summable (fun z => ‖T z‖) →
    ∃ v : SourceRGRawSourceSpace,
      ‖v‖ ≤ (∑' z, ‖T z‖) ∧
      ∀ i, v i = ∑' z : Σ z : HmsosSampledSourceBranchIndex, Q z, T ⟨z.1, z.2, i⟩ := by
  intro Q T hT
  let A := Σ z : HmsosSampledSourceBranchIndex, Q z
  let e : (Σ z : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber z) ≃
      A × SourceRGRawSourceIndex := (Equiv.sigmaProdDistrib Q SourceRGRawSourceIndex).symm
  let F (z : A) (i : SourceRGRawSourceIndex) := T ⟨z.1, z.2, i⟩
  have hs : Summable (fun z : A × SourceRGRawSourceIndex => ‖F z.1 z.2‖) :=
    e.summable_iff.mp hT
  obtain ⟨v, hv, h⟩ := hmsosSampledSourceOutgoingState_of_coordinateMass F hs
  refine ⟨v, hv.trans_eq ?_, h⟩
  exact (e.tsum_eq (fun z : A × SourceRGRawSourceIndex => ‖F z.1 z.2‖)).symm

end TiltedIsing.Impl.RG
