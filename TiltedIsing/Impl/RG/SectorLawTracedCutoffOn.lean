-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTracedOn

/-! # Raising the cold cutoff of a traced sector law -/

public section

namespace TiltedIsing.Impl.RG.Weak51

/-- Raising the cutoff retains the selected law on the common range. -/
theorem packet10_sectorLawSelection_traced_law_eq_of_leOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F)
    {β₀ β₁ β x y : ℝ} (hcut : β₀ ≤ β₁)
    (hβ : (packet10_sectorLawSelection_tracedOn F hF P β₁).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    ((packet10_sectorLawSelection_tracedOn F hF P β₁).select β hβ hb x y hx).val =
      ((packet10_sectorLawSelection_tracedOn F hF P β₀).select β
        ((max_le_max le_rfl hcut).trans hβ) hb x y hx).val := by
  rfl

/-- An annular cumulant producer continues to hold above a higher cold cutoff. -/
theorem packet10_annularEdgeSourceCumulantProducer_traced_monoOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F)
    {β₀ β₁ : ℝ} (hcut : β₀ ≤ β₁)
    (hP9 : Packet10AnnularEdgeSourceCumulantProducer
      (packet10_sectorLawSelection_tracedOn F hF P β₀)) :
    Packet10AnnularEdgeSourceCumulantProducer
      (packet10_sectorLawSelection_tracedOn F hF P β₁) := by
  intro β hβ hb x y hx
  rw [packet10_sectorLawSelection_traced_law_eq_of_leOn F hF P hcut hβ hb hx]
  exact hP9 β ((max_le_max le_rfl hcut).trans hβ) hb x y hx

end TiltedIsing.Impl.RG.Weak51
