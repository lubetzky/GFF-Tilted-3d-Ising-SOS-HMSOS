-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSelectedDiscs
import TiltedIsing.Impl.RG.GaussianUVVacuumZeroFreeCompact
import TiltedIsing.Impl.RG.GaussianUVVacuumZeroFree

/-! # The uniform disc clause on the selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open Filter TiltedIsing.Impl.Reference
open scoped NNReal Topology

/-- The selected charts admit the UV discs on one coupling radius.
On that radius the derivative-first cutoff limit agrees with the
scalar-first cutoff limit for all supported two-source profiles. -/
theorem selectedUVDiscs {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      Nonempty (Disc D g) ∧
      ∀ {cap : ℝ} (J : Fin 2 → Bool → Profile), Packet9FourierSupportedIn cap J →
        ∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
          (𝓝 (packet9UVScalarAt D g J L)) :=
  selectedUVDiscs_of_compactVacuum P fun hlo hd₀ =>
    packet8UVVacuumZeroFree_on_compact_of_transport hlo hd₀
      packet7C3WardUVVacuum_eq_transported_allM

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
