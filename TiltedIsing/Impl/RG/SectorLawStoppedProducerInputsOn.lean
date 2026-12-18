-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceTracedQuarticOn

/-! # Estimates on the stopped run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge TiltedIsing.Impl.Reference

/-- The selection and its identification with the actual stopped run
at the selected point of the scoped chart. -/
structure Packet10StoppedP188AlignmentOn {F : Family} (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputsOn F) where
  support : P188.Pos
  selection : P188.Selection F P.weights support
  cutoff : ℝ
  run_eq : ∀ (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P cutoff).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P cutoff hβ hb hx
    let chart := P.pressureChart β A.stopped hb x y hx
    let i : P.weights.weights :=
      ⟨chart.data.weights A.point.val A.point.property, chart.weights_mem A.point.val A.point.property⟩
    ∃ (hS : selection.start ≤ β) (sites : ℕ ≃ HexCoord)
      (hd : coefficientRgMovingScale selection.B.val selection.q.val β =
        P.nativeScale β ⟨(x, y), hx⟩),
      (P.trajectory β A.stopped hb x y hx A.point.val A.point.property).val =
        (hd ▸ P188.run selection β hS ⟨(x, y), hx⟩ i sites)

/-- The uniform bounds and the common run needed for covariance, on the
same stopped selection that supplies the sector law. -/
structure Packet10SectorLawStoppedProducerInputsForP8On (F : Family) (hF : Admissible F)
    extends Packet10SectorLawStoppedProducerInputsOn F where
  nativeScale_decay : ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
    nativeScale β ξ ≤ coefficientRgMovingScale B q β
  discriminant_floor : ∃ δ βdisc : ℝ, 0 < δ ∧ ∀ (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      toPacket10SectorLawStoppedProducerInputsOn βdisc).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
      F hF toPacket10SectorLawStoppedProducerInputsOn βdisc hβ hb hx
    δ ≤ 4 * Real.pi * (packet7C3Parameters A.trajectory.native).discriminant
  reference_estimates : ∃ βref : ℝ,
    let P := toPacket10SectorLawStoppedProducerInputsOn
    let I := {β : ℝ //
      (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βref).threshold ≤ β ∧
      β ∈ (F.D.slice β).betaRange} × F.K
    let D (i : I) := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
      F hF P βref i.1.property.1 i.1.property.2 i.2.property).trajectory.native
    Packet7C3NativeCouplingSelection D ∧
      ∃ rF : ℝ, 0 < rF ∧ ∀ i g, |g| < rF → ∀ j,
        0 < (packet7C3Field (D i) g j).re ∧ (packet7C3Field (D i) g j).im = 0
  hRun : Packet10StoppedP188AlignmentOn hF toPacket10SectorLawStoppedProducerInputsOn

end TiltedIsing.Impl.RG.Weak51
