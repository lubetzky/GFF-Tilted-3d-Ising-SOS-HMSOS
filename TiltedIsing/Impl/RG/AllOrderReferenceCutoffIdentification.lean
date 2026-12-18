-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic

/-!
# Adapted cutoff identification

The source radial-profile identification and scale shift are in §5.4.1 [`sec:infrared-scales`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### `lem:all-order-reference-sampling#cutoff-identification` -/

/-- The adapted cutoff is the cited admissible radial profile after the linear coordinate
change and scale shift `h = -j` (§5.4.1 [`sec:infrared-scales`]). -/
theorem allOrderReferenceSampling_cutoffIdentification
    (C : AdaptedCutoffConvention) (j : ℕ) (q : ℝ × ℝ) :
    adaptedReferenceCutoff C j q = adaptedDispersionCutoff C j q :=
  adaptedReferenceCutoff_eq_adaptedDispersionCutoff C j q

end TiltedIsing.Impl.RG

/-!
## `lem:all-order-reference-sampling#cutoff-identification`

Verbatim Lean declaration:

```lean
theorem allOrderReferenceSampling_cutoffIdentification
    (C : AdaptedCutoffConvention) (j : ℕ) (q : ℝ × ℝ) :
    adaptedReferenceCutoff C j q = adaptedDispersionCutoff C j q
```

* Paired real dispersions and the invertible real matrix `A`: `C : AdaptedCutoffConvention`,
  whose fields include the source radial profile, positive determinant, and invertible `A`.
* Scale `j` and shifted index `h = -j`: `j`; `adaptedReferenceCutoff` uses this scale shift.
* Adapted cutoff `χ(Aq/s_j)`: `adaptedDispersionCutoff C j q`.
* Cited admissible radial profile after the coordinate change: `adaptedReferenceCutoff C j q`.
-/

