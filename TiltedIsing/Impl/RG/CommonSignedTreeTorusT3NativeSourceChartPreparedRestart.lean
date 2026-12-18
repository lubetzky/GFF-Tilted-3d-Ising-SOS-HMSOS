-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid

/-! # Prepared inputs along the physical regular history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- A nonzero scalar on an incoming moment disappears inside the
normalized connected interaction, with the same kinetic term and field
factor at the preparation shell. -/
theorem physicalT3HybridPreparedOf_smul (j : ℕ) (Y : Algebra G.modes)
    {c : ℂ} (hc : c ≠ 0) :
    physicalT3HybridPreparedOf G A u j (c • Y) =
      physicalT3HybridPreparedOf G A u j Y := by
  simp only [physicalT3HybridPreparedOf, map_smul, smul_eq_mul, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- The next prepared input of the actual regular history can be computed
from the previous prepared step alone. The scalar accumulated before
integration drops out when preparing the receiving shell. -/
theorem physicalT3RegularMoment_prepared_succ (UV : Algebra G.modes) (j : ℕ)
    (hEven : GrassmannEven (physicalT3RegularMoment G A u UV j))
    (hScalar : grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) ≠ 0) :
    physicalT3HybridPreparedOf G A u (j + 1) (physicalT3RegularMoment G A u UV (j + 1)) =
      physicalT3HybridPreparedOf G A u (j + 1)
        (physicalT3PreparedStep G A u j
          (physicalT3HybridPreparedOf G A u j (physicalT3RegularMoment G A u UV j))) := by
  rw [physicalT3RegularMoment_succ_eq_hybridStep,
    physicalT3HybridStep_eq_smul_preparedStep G A u j _ hEven hScalar,
    physicalT3HybridPreparedOf_smul G A u (j + 1) _ hScalar]

end TiltedIsing.Impl.RG.Packet3
