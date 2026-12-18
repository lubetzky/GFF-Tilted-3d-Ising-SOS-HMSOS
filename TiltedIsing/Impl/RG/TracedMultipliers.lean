-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceTraced
public import TiltedIsing.Impl.RG.ReferenceRunBilinear
import TiltedIsing.Impl.RG.WardNonvanishing

/-! # Ward and ultraviolet multiplier inputs on the traced stopped run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

variable {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
  {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {A : Packet10SectorLawTraceAt P hb hx} {m C ρ σ r : ℝ}

/-- The labelled Ward match gives the Ward field on the stopped member.
The tested terminal clause gives bilinearity on the pairs used at radius `r`. -/
theorem packet8_traced_ward_of_labelledMatch
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (hTerminal : Packet8ReferenceTerminalTailClause A.trajectory.native M.coupling
      (packet8TestPairs r))
    (hWardMatch : Packet8WardMultiplierInputPair A.trajectory.native M.coupling r) :
    Packet8WardMultiplierInput A.trajectory.native M.coupling (packet8NativeBall r) :=
  packet8WardMultiplierInput_of_pairs_clause
    (abs_tau_lt_one _ (M.density.coupling_small.trans_lt (M.cold_small.trans_le (min_le_right _ _))))
    (packet8PlaneRunBilinearFor_of_clause hTerminal) hWardMatch

/-- The labelled conversion of the measured Gaussian input gives the UV
multiplier field on the same stopped member. -/
theorem packet8_traced_uvMultiplier_of_labelledMatch
    (M : Packet8TracedCovarianceMember A m C ρ σ)
    (hTerminal : Packet8ReferenceTerminalTailClause A.trajectory.native M.coupling
      (packet8TestPairs r))
    (hM4UV : Packet8GaussianUVInputMeasured A.trajectory.native →
      Packet8UVMultiplierInputPair A.trajectory.native M.coupling r) :
    Packet8GaussianUVInputMeasured A.trajectory.native →
      Packet8UVMultiplierInput A.trajectory.native M.coupling (packet8NativeBall r) :=
  fun hGaussian =>
    packet8UVMultiplierInput_of_pairs_clause
      (packet8PlaneRunBilinearFor_of_clause hTerminal) (hM4UV hGaussian)

end TiltedIsing.Impl.RG.Weak51
