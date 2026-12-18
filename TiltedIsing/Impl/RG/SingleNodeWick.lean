-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Wick
public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance

/-!
# The one-node connected Gaussian expectation

The source discusses connected Gaussian expectations at Theorem 5.10 [`thm:truncated_expectation_bound`].
Its displayed theorem states the `n = 1` empty-input value at Theorem 5.10 [`thm:truncated_expectation_bound`], and the proof invokes
Wick's rule in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. This module supplies the finite covariance-moment carrier for the
nonempty one-node case in that proof route.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers

/-- The ordered integrated pair monomial in the doubled-variable realization of the project's
Gaussian Berezin functional (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
noncomputable def singleNodeIntegratedInsertion {n q : ℕ}
    (black white : Fin q ↪ Fin n) : Algebra (n + n) :=
  (List.ofFn fun i : Fin q =>
    pair (windowIndex n (black i)) (windowIndex n (white i))).prod

/-- The one-node connected expectation is the project's normalized Gaussian Berezin functional
applied to the integrated pair monomial. The doubled kernel realizes arbitrary covariance `g`,
including singular covariances (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
noncomputable def singleNodeConnectedExpectation {n q : ℕ}
    (g : Matrix (Fin n) (Fin n) ℂ) (_hq : 0 < q)
    (black white : Fin q ↪ Fin n) : ℂ :=
  windowGaussianExpectation g (singleNodeIntegratedInsertion black white)

/-- The one-node connected expectation obeys the Wick determinant rule for arbitrary finite
covariance matrices, including singular covariances (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
theorem singleNodeWick {n q : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hq : 0 < q)
    (black white : Fin q ↪ Fin n) :
    singleNodeConnectedExpectation g hq black white =
      (Matrix.of fun i j => g (white j) (black i)).det := by
  simpa [singleNodeConnectedExpectation, singleNodeIntegratedInsertion] using
    windowGaussianExpectation_wick g black white

/-- Compatibility with the Berezin/Wick API when the covariance is presented as the
inverse of a nonsingular quadratic kernel. This conditional comparison is a helper only; the
source one-node statement above has no nonsingularity premise. -/
theorem singleNodeWick_of_inverseCovariance {n q : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (hq : 0 < q)
    (black white : Fin q ↪ Fin n) :
    gaussianExpectation K hK
        (List.ofFn fun i => pair (black i) (white i)).prod =
      singleNodeConnectedExpectation (propagator K hK) hq black white := by
  rw [gaussianExpectation_wick K hK black white,
    singleNodeWick (propagator K hK) hq black white]

/-! ### Statement — `prop:conditional-first-step#single-node-wick`

Lean statement, verbatim:

```lean
theorem singleNodeWick {n q : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hq : 0 < q)
    (black white : Fin q ↪ Fin n) :
    singleNodeConnectedExpectation g hq black white =
      (Matrix.of fun i j => g (white j) (black i)).det
```

- Single input vertex in the cumulant expansion: the one-node expectation carrier
  `singleNodeConnectedExpectation`.
- One nonempty integrated Grassmann monomial with `q` black and `q` white occurrences:
  `_hq : 0 < q`, with `black` and `white` embeddings indexing distinct field occurrences.
- Integrated covariance: `g`.
- Wick determinant of the integrated occurrences: the conclusion, with row
  `i` using black occurrence `black i` and column `j` using white occurrence `white j`.
- Source-text status: the exact nonempty `n=1` case is not separately displayed in the theorem
  at Theorem 5.10 [`thm:truncated_expectation_bound`]; its stated justification is Wick's rule in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`].
-/

end TiltedIsing.Impl.RG

