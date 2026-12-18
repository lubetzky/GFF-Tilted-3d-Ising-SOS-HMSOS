-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PhysicalDispersion

/-!
# Moving fast covariance symbol

This is the fast multiplier in Lemma 5.26 [`lem:dressed-dispersion-family`]. The source extends the
quotient by zero through neighborhoods of the bare zeros. On the nonzero set of the bare
dispersion the multiplier is exactly `(1 - X_y) / μ`; the theorem states the quotient clause
with the nonvanishing premise.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### Eq. (5.22) [`eq:moving-fast-covariance`] -/

/-- The moving fast covariance multiplier, extended by zero at zeros of the bare dispersion
(eq. (5.22) [`eq:moving-fast-covariance`]). -/
noncomputable def movingFastCovarianceSymbol (P : PhysicalDispersionSetup)
    (k : ℝ × ℝ) : ℂ :=
  if _hzero : P.mu k = 0 then 0 else
    (1 - (physicalDispersionCutoff P k : ℂ)) / P.mu k

/-- On the domain where the bare covariance denominator is nonzero, the moving fast multiplier
is the quotient displayed in the source. The nonvanishing condition is the formula's
well-definedness premise (eq. (5.22) [`eq:moving-fast-covariance`]). -/
theorem movingFastCovariance_sourceFormula (P : PhysicalDispersionSetup) (k : ℝ × ℝ)
    (hμ : P.mu k ≠ 0) :
    movingFastCovarianceSymbol P k =
      (1 - (physicalDispersionCutoff P k : ℂ)) / P.mu k := by
  simp [movingFastCovarianceSymbol, hμ]

end TiltedIsing.Impl.RG

/-!
## `eq:moving-fast-covariance`

Verbatim Lean declaration:

```lean
theorem movingFastCovariance_sourceFormula (P : PhysicalDispersionSetup) (k : ℝ × ℝ)
    (hμ : P.mu k ≠ 0) :
    movingFastCovarianceSymbol P k =
      (1 - (physicalDispersionCutoff P k : ℂ)) / P.mu k
```

* Moving cutoff `X_y`: `physicalDispersionCutoff P k`.
* Bare dispersion `μ`: `P.mu k`.
* Every torus momentum `k`: the quantifier `k : ℝ × ℝ`, representing the universal-cover
  momentum coordinate of the torus symbol.
* The source quotient formula: the conclusion, with `movingFastCovarianceSymbol` its source
  multiplier.
* Quotient well-definedness: `hμ : P.mu k ≠ 0`.

The multiplier's full-carrier definition uses the source proof's extension by zero at bare zeros.
-/

