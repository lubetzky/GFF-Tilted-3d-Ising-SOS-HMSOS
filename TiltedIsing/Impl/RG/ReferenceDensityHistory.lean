-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance

/-! # Reference readouts consumed by the density comparison -/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The reference coupling and quartic are in original dimer units. The field
and raw density are the readouts after the restart, indexed by `j = -h`. -/
structure Packet8ReferenceDensityHistory (D : AdaptedInfraredCutoffData) where
  coupling : ℝ → ℝ
  quartic : ℝ → ℕ → ℝ
  field : ℝ → ℕ → {z : ℝ // 0 < z}
  rawDensity : ℝ → ℕ → Fin 2 → ℂ

/-- Normalize by the outgoing field factor and calibrate by the initial
outgoing density in the same chirality. -/
noncomputable def Packet8ReferenceDensityHistory.density {D : AdaptedInfraredCutoffData}
    (R : Packet8ReferenceDensityHistory D) (g : ℝ) (j : ℕ) (ω : Fin 2) : ℂ :=
  (R.rawDensity g j ω / ((R.field g (j + 1)).val : ℂ)) /
    (R.rawDensity g 0 ω / ((R.field g 1).val : ℂ))

end TiltedIsing.Impl.RG
