-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn

/-! # Common activity for the stopped calibration estimates -/

public section

namespace TiltedIsing.Impl.RG.Weak51

/-- Use the activity supplied by reference admission at the smaller of the
finite-unit and recurrence caps. The physical admission and the difference
comparison then use that same activity on the same stopped selection. -/
theorem packet9RouteB_calibrationCommonActivity_of_stoppedEstimates
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (reference physical difference : ℝ →
      ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
        (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx),
        Packet8StoppedReferenceAt A.trajectory.native
          (packet8_stoppedReference_of_packet5On P).ρ
          (packet8_stoppedReference_of_packet5On P).σ → Prop)
    (δ₀ δRec : ℝ) (hδ₀ : 0 < δ₀) (hδRec : 0 < δRec)
    (hReference : ∀ cap : ℝ, 0 < cap → ∃ δ : ℝ, 0 < δ ∧ δ ≤ cap ∧
      Packet8AtomicEventuallyOn P (reference δ))
    (hPhysical : ∀ δ : ℝ, 0 < δ → Packet8AtomicEventuallyOn P (physical δ))
    (hDifference : ∀ δ : ℝ, 0 < δ → Packet8AtomicEventuallyOn P (difference δ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min δ₀ δRec ∧
      Packet8AtomicEventuallyOn P (reference δ) ∧
      Packet8AtomicEventuallyOn P (physical δ) ∧
      Packet8AtomicEventuallyOn P (difference δ) := by
  obtain ⟨δ, hδ, hCap, hRefAt⟩ := hReference (min δ₀ δRec) (lt_min hδ₀ hδRec)
  exact ⟨δ, hδ, hCap, hRefAt, hPhysical δ hδ, hDifference δ hδ⟩

end TiltedIsing.Impl.RG.Weak51
