-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferReceivingMoments
public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
import Mathlib.Tactic

/-! # The marked-weight form of a native mixed receiving row -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Package the four Wick moments of a native receiving row in the
two-mark record used by the formal connected logarithm. -/
@[expose] noncomputable def nativeReceivingMarkedWeight
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L)) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius D) L) :=
  let prep (Z : Alg (irDim (packet7InitialRadius D) L)) :=
    substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
  let F := partialWick (nativeReceivingCovariance D g L j)
  let U := nativeReceivingWeight D g L j
  ⟨F U, F (U * prep X), F (U * prep Y), F (U * (prep X * prep Y + prep H))⟩

/-- The native mixed scalar is exactly the scalar connected coefficient
of this same finite receiving weight, with the joint endpoint retained. -/
theorem nativeReceivingMixed_scalar_eq_markedWeightLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L))
    (hV : nativeReceivingVacuum D g L j ≠ 0) :
    scalarPart (nativeReceivingMixed D g L j Y (X, H)) =
      scalarPart (nativeReceivingMarkedWeight D g L j X Y H).mixedLog := by
  rw [scalarPart_nativeReceivingMixed_eq_moments D g L j X Y H hV]
  have hOrd : scalarPart (nativeReceivingMarkedWeight D g L j X Y H).ordinary =
      nativeReceivingVacuum D g L j := by
    simp [nativeReceivingMarkedWeight, nativeReceivingVacuum]
  rw [Packet7C3MarkedWeight.scalarPart_mixedLog _ (by rw [hOrd]; exact hV)]
  simp [nativeReceivingMarkedWeight, nativeReceivingMoment, nativeReceivingVacuum]

end TiltedIsing.Impl.Reference.Packet7R1

end
