-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
public import TiltedIsing.Impl.Reference.PositionShellInstances

/-! # Zero extension of carried and Wick plane rows -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
  (contacts : NativePositionWordLabels C) (D : AdaptedInfraredCutoffData)
  (g : ℂ) (j : ℕ) (U : NativePositionWords labels) (a : ∀ m, C m → ℂ)

/-- A carry branch of a zero-extended incoming word remains zero after trim. -/
theorem nativePositionShellRowsP_carry_eq_zero_of_input
    {m : Fin 2} (i : I m) (b : (nativePositionCarryTrim labels i).Branch)
    (hi : U m i = 0) :
    nativePositionShellRowsP labels contacts D g j U a m (.carry i b) = 0 := by
  unfold nativePositionShellRowsP nativePositionShellCoefficients
  dsimp only
  rw [hi, smul_zero, NativePositionTrim.measure_zero, smul_zero]
  rfl

/-- A Wick branch using a zero-extended incoming word remains zero after
the full retained-subset sum, trim and receiving field division. -/
theorem nativePositionShellRowsP_wick_eq_zero_of_input
    {m : Fin 2} {r : ℕ} (p : NativePositionShellTuple I m r)
    (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i))) (hK : 0 < K.pairs)
    (b : (K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)).Branch)
    (v : Fin (r+1)) (hv : U _ (p v) = 0) :
    nativePositionShellRowsP labels contacts D g j U a m (.wick r p K hK b) = 0 := by
  unfold nativePositionShellRowsP nativePositionShellCoefficients
  dsimp only
  unfold NativePositionRetainedSubset.trimmedCoefficient
  rw [K.coefficient_eq_zero_of_exists_zero D g j _ _ _ _ _ _ v hv,
    NativePositionTrim.measure_zero, smul_zero]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
