-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeReferenceCoordinate
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeFixedModeSobolev

/-! # The reference-height coordinate-change proposition

Assembles the source's uniform compactly supported smooth-test estimate and the local 
negative Sobolev estimate modulo constants. The clause uses the fixed, k-independent,
zero-mean Lipschitz sine representatives, to which the Palm estimate applies directly
(the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]).
Both estimates hold in probability under the normalized Palm law, the Sobolev one for s > 2;
Proposition 6.6 states almost sure convergence, and local H⁻ˢ convergence for every s > 0.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- A weaker form of the comparison eq. (6.6) [`eq:reference-coordinate-change`] of
Proposition 6.6 [`prop:physical-height-transfer`]. Proposition 6.6 states almost sure convergence,
uniformly over the tests, and convergence in local H⁻ˢ for every s > 0. This theorem gives
convergence in probability under the normalized Palm law, with Sobolev threshold s > 2 on each
rectangle. Besides the law `L`, its hypotheses are `hMix`, a mixing hypothesis that
Proposition 6.6 does not assume, and `hvar`, an expanded form of its moment hypothesis (see
`HmsosDiagonalHeightSecondMoment`); the mean-gradient hypothesis of Proposition 6.6 is not
assumed. The first clause is `det A = ρ₃` from eq. (6.1) [`eq:physical-coordinate-matrix`].
The window form for every s > 0, also in probability, is
`coordinateChangeWindowErrorVanishesInProbability`. The error event in the second clause is
uniform over the bounded C¹ family supported in `K`; the third clause is the local
H^{-s} error, represented by the normalized fixed sine modes after subtracting their means with
one fixed bump. -/
theorem prop_reference_coordinate_change
    (L : StationaryErgodicLozengeLaw)
    (hMix : HmsosMixingLozengeLaw L)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∀ (K : Set DiagonalPoint), IsCompact K →
      ∀ (Ctest : ℝ), 0 < Ctest →
        Matrix.det (coordinateChangeReferenceMatrix L) = lozengeOrientationDensity L 2 ∧
        (∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
              (coordinateChangeReferenceCoordinateSuccessEvent L K
                ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) /
              lozengeOrientationDensity L 2)
            atTop (𝓝 1)) ∧
        ∀ (U : CorrectionRectangle) (s : ℝ), 2 < s →
          ∃ ClocSob : ℝ, 0 ≤ ClocSob ∧ ∀ δ : ℝ, 0 < δ →
            Filter.Tendsto
              (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
                {M | ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
                  ((coordinateChangeRectangleSineC1Constant U *
                      Real.sqrt (U.eigenvalue j)) *
                    (TiltedIsing.testPairing
                        (coordinateChangePalmReferenceHeightMeasure L)
                        ⟨n + 1, Nat.succ_pos n⟩
                        (coordinateChangeProductTest
                          (coordinateChangeRectangleMeanZeroSineModeNormalized U j))
                        (physicalPalmReferenceHeight M) -
                      coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
                        (coordinateChangeRectangleMeanZeroSineModeNormalized U j)
                        ((n : ℝ) + 1))) ^ 2 < δ}) /
                  lozengeOrientationDensity L 2)
              atTop (𝓝 1) := by
  intro K hK Ctest hCtest
  obtain ⟨hdet, Cloc, hCloc, htests⟩ :=
    coordinateChangeReferenceCoordinate_testFunctionClause
      L hMix hvar K hK Ctest hCtest
  refine ⟨hdet, ⟨Cloc, hCloc, htests⟩, ?_⟩
  intro U s hs
  exact coordinateChangeReferenceCoordinate_fixedModeSobolevClause L hvar U s hs

/-! ### Statement — `prop_reference_coordinate_change`, a weaker form of Proposition 6.6 [`prop:physical-height-transfer`]

Lean statement, verbatim:

```lean
theorem prop_reference_coordinate_change
 (L: StationaryErgodicLozengeLaw)
 (hMix: HmsosMixingLozengeLaw L)
 (hvar: HmsosDiagonalHeightSecondMoment L):
 ∀ (K: Set DiagonalPoint), IsCompact K →
 ∀ (Ctest: ℝ), 0 < Ctest →
 Matrix.det (coordinateChangeReferenceMatrix L) = lozengeOrientationDensity L 2 ∧
 (∃ Cloc: ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
 Filter.Tendsto
 (fun n: ℕ => ((L.measure.restrict physicalPalmSection).real
 (coordinateChangeReferenceCoordinateSuccessEvent L K
 ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) /
 lozengeOrientationDensity L 2)
 atTop (𝓝 1)) ∧
 ∀ (U: CorrectionRectangle) (s: ℝ), 2 < s →
 ∃ ClocSob: ℝ, 0 ≤ ClocSob ∧ ∀ δ : ℝ, 0 < δ →
 Filter.Tendsto
 (fun n: ℕ => ((L.measure.restrict physicalPalmSection).real
 {M | ∑' j: ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
 ((coordinateChangeRectangleSineC1Constant U *
 Real.sqrt (U.eigenvalue j)) *
 (TiltedIsing.testPairing
 (coordinateChangePalmReferenceHeightMeasure L)
 ⟨n + 1, Nat.succ_pos n⟩
 (coordinateChangeProductTest
 (coordinateChangeRectangleMeanZeroSineModeNormalized U j))
 (physicalPalmReferenceHeight M) -
 coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
 (coordinateChangeRectangleMeanZeroSineModeNormalized U j)
 ((n: ℝ) + 1))) ^ 2 < δ}) /
 lozengeOrientationDensity L 2)
 atTop (𝓝 1)
```

* §6.1 [`sec:quantitative-coordinate-change`], stationary ergodic law, positive orientation densities and the reference matrix:
 `L` and `coordinateChangeReferenceMatrix L`; the determinant conclusion is the first
 conjunct. The mixing hypothesis `hMix` is a Lean hypothesis that
 Proposition 6.6 [`prop:physical-height-transfer`] does not assume.
* §6.1 [`sec:quantitative-coordinate-change`], every smooth compactly supported zero-mean test and uniformity on a bounded
 C¹ family in a fixed compact: the second conjunct, parameterized by `K`, `Ctest`, and `ε`,
 uses `coordinateChangeReferenceCoordinateSuccessEvent`.
* §6.1 [`sec:quantitative-coordinate-change`], diagonal height second moment: `hvar: HmsosDiagonalHeightSecondMoment L`, an expanded Lean form of the paper's
 bound `E|g(x)|² ≤ C log(2+|x|)` at lattice vertices (the bound at every real diagonal point, with integrability and its square-root consequence).
* §6.1 [`sec:quantitative-coordinate-change`], local negative Sobolev convergence modulo constants (every `s>0` in Proposition 6.6; here each `s>2`): the third
 conjunct, for each rectangle `U`, uses the sine coefficients with their spectral scale.
 The representatives are fixed Lipschitz tests, integral zero by subtraction of the same fixed
 bump, so no k-dependent smooth approximation occurs.
* Both clauses are convergence in probability, where Proposition 6.6 has almost sure convergence:
 the normalized Palm mass of the success event tends to one;
 `physicalPalmSection` has mass `ρ₃`, and the denominator is `lozengeOrientationDensity L 2`.
-/

end TiltedIsing.Impl.Transfer

end
