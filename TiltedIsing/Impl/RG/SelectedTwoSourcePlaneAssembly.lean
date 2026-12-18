-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourcePlane
import TiltedIsing.Impl.RG.GaussianUVQuadraticFormOn

/-! # Assembling the selected two-source plane input -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory TiltedIsing.Impl.Reference
open UVPairDraft
open scoped NNReal SchwartzMap Topology

/-- The selected UV quadratic form and the signed anchored shell
limits give the joint plane input on one common coupling radius. -/
theorem selectedTwoSourcePlane_of_anchoredShell
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hShell : ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart P.hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f) :
    SelectedTwoSourcePlane P := by
  obtain ⟨Ru, hRu, Hu⟩ := selectedUVQuadraticForm P
  obtain ⟨Rs, hRs, cap, hcap, Hs⟩ := hShell
  refine ⟨min Ru Rs, lt_min hRu hRs, cap, hcap, ?_⟩
  intro i g hg
  obtain ⟨hd, hu⟩ := Hu i g (hg.trans_le (min_le_left ..))
  exact ⟨hd, fun d J hJ => hu d J hJ, Hs i g (hg.trans_le (min_le_right ..))⟩

end TiltedIsing.Impl.RG.Weak51
