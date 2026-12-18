-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFull
public import TiltedIsing.Impl.RG.SectorLawTracedStoppedTrajectoryOn
import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse

public section

namespace TiltedIsing.V2

open Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The chart's canonical law carries the uniform response and is the limit
along every admissible cofinal sequence. -/
theorem traceCanonicalResponseV2_1 {F : Family}
    (P : Packet10SectorLawStoppedProducerInputsOn F) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧
      ∀ᶠ β : ℝ in atTop, ∀ {x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
        {hx : (x, y) ∈ F.K} (A : Packet10SectorLawTraceAtOn P hb hx),
        let U := P.pressureChart β A.stopped hb x y hx
        let ν := U.data.law A.point.val A.point.property
        CanonicalLimitV2_1 (F.D.slice β) hb (coefficientRgSlopeMemSlice F.range hx β)
          (U.data.weights A.point.val A.point.property) ν ∧
        ∃ R : CoefficientRgBulkSourceResponseData ν, R.C ≤ C ∧ s₀ ≤ R.s₀ := by
  obtain ⟨C, s₀, hC, hs₀, _, _, _, _, base, _, hCan⟩ := P.scopedLaw P.weights
  refine ⟨C, s₀, hC, hs₀, ?_⟩
  filter_upwards [eventually_ge_atTop base] with β hβ
  intro x y hb hx A
  let U := P.pressureChart β A.stopped hb x y hx
  have hChart := U.data.canonical_limit A.point.val A.point.property
  obtain ⟨T, hT, hscale, _⟩ := hChart
  obtain ⟨_, h⟩ := hCan β hβ hb
  obtain ⟨ν, _, _, R, hR, hsR, hlim⟩ :=
    h ⟨T, hT, hscale⟩ (x, y) hx _ (U.weights_mem A.point.val A.point.property)
  have hCofinal V hV hsc := ((hlim ∅).2 V hV hsc).imp fun _ hAt => hAt.1
  have heq := coefficientRgCanonicalLaw_eq_of_cofinalCylinders
    (U.data.canonical_limit A.point.val A.point.property) (ν := ν) hCofinal
  dsimp only
  unfold CanonicalLimitV2_1
  refine ⟨⟨U.data.canonical_limit A.point.val A.point.property, ?_⟩, ?_⟩
  · rw [heq]
    exact hCofinal
  · rw [heq]
    exact ⟨R, hR, hsR⟩

/-- The stopped readout supplies the shell sum on the trajectory that
carries the trace's log-MGF germ. -/
theorem traceShellSummableV2_1 {F : Family} (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ)
    {β x y : ℝ}
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
    ∀ E : Finset CoefficientRgEdge, ∃ r : ℝ, 0 < r ∧
      ∀ u : CoefficientRgFiniteSource E, ‖u‖ < r →
        Summable (fun j => A.trajectory.shellSource j u) := by
  intro A E
  let R := P.nativeReadout β A.stopped hb x y hx A.point.val A.point.property
  refine ⟨(R.response E).radius, (R.response E).radius_pos, ?_⟩
  intro u hu
  rw [packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF P β₀ hβ hb hx]
  simpa only [R.scaleTerm_eq E] using (R.response E).scale_summable u hu

end TiltedIsing.V2
