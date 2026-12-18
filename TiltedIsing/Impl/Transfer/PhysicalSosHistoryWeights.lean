-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosMatchingFibers

/-! # Complete SOS history weights in the matching disintegration

The actual excess weight equals the product of the
Boltzmann weights of both sorting defects. This identifies the weight in
the new unrestricted matching fiber with the source two-step history weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section

/-- The complete physical weight is the product of the two actual sorting
weights. -/
theorem physicalSosMatchingFiber_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M) :
    physicalSosHeightWeight β S.1 =
      Real.exp (-β * (physicalSosE2 n S.1.1 (physicalSosT2Height S.1.1) : ℝ)) *
      Real.exp (-β * (physicalSosE1 n (physicalSosT2Height S.1.1)
        (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) : ℝ)) := by
  have he := (eq_physical_sos_excess n Θ₁ Θ₂ S.1.1 S.1.2).2.2.1
  change physicalHmsosExcessEnergy n Θ₁ Θ₂ S.1.1 =
    physicalSosE2 n S.1.1 (physicalSosT2Height S.1.1) +
      physicalSosE1 n (physicalSosT2Height S.1.1) (physicalSosFinalHeight S.1.1) at he
  rw [S.2] at he
  unfold physicalSosHeightWeight
  rw [he,Int.cast_add,← Real.exp_add]
  congr 1
  ring

end
end TiltedIsing.Impl.Transfer
