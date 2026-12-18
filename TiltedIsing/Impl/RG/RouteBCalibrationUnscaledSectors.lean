-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale
public import TiltedIsing.Impl.RG.RouteBReferenceRawSectorEnvelope

import TiltedIsing.Impl.RG.RouteBAllOrderSourceScalePrepared

/-! # Restore the source units in the higher prepared sectors -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- A nonzero rescaling of the complete source table preserves the
summability of each field-pinned sector. -/
theorem correctionSector_summable_of_allOrderScale
    {D : KernelChart} (X : Item5PrescribedExpansion D)
    {ell : ℂ} (hell : ell ≠ 0) (j : ℕ) {κ b s : ℝ} {m : ℕ} (c : Fin m → Fin 3)
    (h : Summable (correctionSectorRow ((X.routeBAllOrderScale ell).toPrimitive.sourcePrepared j)
      c κ b s)) :
    Summable (correctionSectorRow (X.toPrimitive.sourcePrepared j) c κ b s) := by
  apply (summable_mul_left_iff (pow_ne_zero m (norm_ne_zero_iff.mpr hell))).mp
  refine h.congr ?_
  intro z
  unfold correctionSectorRow correctionRelativeSourceMass
  rw [X.routeBAllOrderScale_sourcePrepared]
  simp only [List.length_ofFn, norm_mul, norm_pow]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
