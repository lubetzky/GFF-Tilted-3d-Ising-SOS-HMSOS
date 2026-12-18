-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringSource
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeGoodCore

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Assemble the reference-height coordinate change

The shared Palm `Good` core controls the physical and diagonal volume integrals uniformly over a
fixed compactly supported `C¹` family. The source centering estimate changes the physical volume
integral to the frozen centered Palm field pairing with an `O(k⁻¹)` error. This is the
test-function part of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- The two-dimensional matrix `A = I - e αᵀ`, with `e=(1,1)` and
`α=(ρ₁,ρ₂)`, from Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeReferenceMatrix (L : StationaryErgodicLozengeLaw) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 then
      if j = 0 then 1 - lozengeOrientationDensity L 0
      else -lozengeOrientationDensity L 1
    else if j = 0 then -lozengeOrientationDensity L 0
      else 1 - lozengeOrientationDensity L 1

/-- The source matrix has determinant `ρ₃`; the density sum follows from the three matching
orientations partitioning the plane matching space. -/
theorem coordinateChangeReferenceMatrix_det (L : StationaryErgodicLozengeLaw) :
    Matrix.det (coordinateChangeReferenceMatrix L) = lozengeOrientationDensity L 2 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let ρ := lozengeOrientationDensity L
  have hpart := sum_measureReal_preimage_singleton (μ := L.measure)
    (Finset.univ : Finset (Fin 3))
    (fun i _ => orientation_event_measurable (blackVertex (0, 0)) i)
  have hsum : ∑ i : Fin 3, ρ i = 1 := by
    simpa [ρ, lozengeOrientationDensity, Set.preimage] using hpart
  have hsum' : ρ 0 + ρ 1 + ρ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  rw [Matrix.det_fin_two]
  simp [coordinateChangeReferenceMatrix, ρ]
  linarith

/-- Uniform-in-test success event for the centered physical field pairing and the diagonal
coordinate integral. The test pairing is the frozen `testPairing` applied to the Palm
reference-height law, with scale `k` and coordinate map `A`. -/
def coordinateChangeReferenceCoordinateSuccessEvent
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k : ℕ+) (Ctest ε : ℝ) :
    Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  {M | M ∈ physicalPalmSection →
    ∀ F : DiagonalPoint → ℝ,
      ContDiff ℝ ∞ F → HasCompactSupport F → (∫ x, F x = 0) →
      (∀ x, x ∉ K → F x = 0) →
      (∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|) →
      |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
          (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F (k : ℝ)| < ε}

/-- A weaker form of the test-function and uniform-in-`C¹` clause of
Proposition 6.6 [`prop:physical-height-transfer`]. On the horizontal-face Palm law, for every fixed compact support
and bounded `C¹` family of smooth zero-mean tests, the normalized Palm probability that the
coordinate error is below `ε` for every test of the family tends to one; that is, the error tends
to zero in probability, uniformly over the family. Proposition 6.6 states almost sure convergence,
eq. (6.6) [`eq:reference-coordinate-change`]. Besides the law `L`, the hypotheses are `hMix`, a mixing
hypothesis that Proposition 6.6 does not assume and that this proof does not use, and `hvar`, an
expanded form of the moment hypothesis of Proposition 6.6 (see `HmsosDiagonalHeightSecondMoment`);
the mean-gradient hypothesis of Proposition 6.6 is not assumed. -/
theorem coordinateChangeReferenceCoordinate_testFunctionClause
    (L : StationaryErgodicLozengeLaw)
    (hMix : HmsosMixingLozengeLaw L)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    Matrix.det (coordinateChangeReferenceMatrix L) = lozengeOrientationDensity L 2 ∧
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
          (coordinateChangeReferenceCoordinateSuccessEvent L K
            ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hdet := coordinateChangeReferenceMatrix_det L
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  obtain ⟨Cloc, hCloc, hGoodMass⟩ :=
    coordinateChangeSupportGoodCore_tendsto_mass L hvar K hK Ctest hCtest
  obtain ⟨R, hcenter⟩ := st_cc_center L K hK Ctest hCtest.le
  let Ccenter :=
    (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
      |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
      (Ctest / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2
  have hCcenter : 0 ≤ Ccenter := by
    dsimp [Ccenter]
    positivity
  have hscale : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨hdet, Cloc, hCloc, ?_⟩
  intro ε hε
  let ε₀ := ε / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hGoodLimit : Filter.Tendsto
      (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
        (coordinateChangeSupportGoodCore L K ((n : ℝ) + 1) Ctest Cloc ε₀)) /
          lozengeOrientationDensity L 2) atTop (𝓝 1) :=
    (hGoodMass ε₀ hε₀).comp hscale
  have hcenterSmall : Filter.Tendsto
      (fun n : ℕ => Ccenter / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_mul] using
      (tendsto_const_nhds.div_atTop hscale :
        Filter.Tendsto (fun n : ℕ => Ccenter / ((n : ℝ) + 1)) atTop (𝓝 0))
  have heventuallyCenter : ∀ᶠ n : ℕ in atTop,
      Ccenter / ((n : ℝ) + 1) < ε₀ :=
    hcenterSmall.eventually (Iio_mem_nhds hε₀)
  let μ := L.measure.restrict physicalPalmSection
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hmass : μ.real Set.univ = lozengeOrientationDensity L 2 := by
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  have hsubset : ∀ᶠ n : ℕ in atTop,
      coordinateChangeSupportGoodCore L K ((n : ℝ) + 1) Ctest Cloc ε₀ ⊆
        coordinateChangeReferenceCoordinateSuccessEvent L K
          ⟨n + 1, Nat.succ_pos n⟩ Ctest ε := by
    filter_upwards [heventuallyCenter] with n hn
    intro M hM
    rcases hM with ⟨hsection, hgood⟩
    change M ∈ physicalPalmSection → _
    intro _hsection
    intro F hF hcompact hzero hsupport hLip
    have hscaled : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) = (n : ℝ) + 1 := by
      norm_num
    have hcoord := (hgood hsection).2 F hF hcompact hzero hsupport hLip
    have hcent := hcenter M F hF hcompact hzero hsupport hLip
      ⟨n + 1, Nat.succ_pos n⟩
    have hcent' :
        |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
            ((n : ℝ) + 1) -
          TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
            (physicalPalmReferenceHeight M)| ≤ Ccenter / ((n : ℝ) + 1) := by
      simpa [Ccenter, hscaled, div_eq_mul_inv, mul_assoc] using hcent
    have hsum :
        |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
            ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
            (physicalPalmReferenceHeight M) -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
            ((n : ℝ) + 1)| ≤
        Ccenter / ((n : ℝ) + 1) + ε₀ := by
      calc
        _ = |(TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
                ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
                (physicalPalmReferenceHeight M) -
              coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
                ((n : ℝ) + 1)) +
            (coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1) -
              coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
                ((n : ℝ) + 1))| := by ring_nf
        _ ≤ |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
              ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F)
              (physicalPalmReferenceHeight M) -
            coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1)| +
            |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1) -
            coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F
              ((n : ℝ) + 1)| := abs_add_le _ _
        _ ≤ Ccenter / ((n : ℝ) + 1) + ε₀ := by
          exact add_le_add (by simpa [abs_sub_comm] using hcent') hcoord
    have hlt : Ccenter / ((n : ℝ) + 1) + ε₀ < ε := by
      dsimp [ε₀] at *
      linarith
    simpa [hscaled] using lt_of_le_of_lt hsum hlt
  have hlower : ∀ᶠ n : ℕ in atTop,
      μ.real (coordinateChangeSupportGoodCore L K ((n : ℝ) + 1)
        Ctest Cloc ε₀) / lozengeOrientationDensity L 2 ≤
      μ.real (coordinateChangeReferenceCoordinateSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε) / lozengeOrientationDensity L 2 := by
    filter_upwards [hsubset] with n hn
    exact div_le_div_of_nonneg_right
      (measureReal_mono hn (by finiteness)) hρ.le
  have hupper (n : ℕ) :
      μ.real (coordinateChangeReferenceCoordinateSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε) / lozengeOrientationDensity L 2 ≤ 1 := by
    have hmeasure := measureReal_mono (μ := μ)
      (Set.subset_univ (coordinateChangeReferenceCoordinateSuccessEvent L K
        ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) (by finiteness)
    rw [hmass] at hmeasure
    exact (div_le_iff₀ hρ).2 (by simpa using hmeasure)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hGoodLimit tendsto_const_nhds
    hlower (Filter.Eventually.of_forall hupper)

/-! ### Statement — test-function clause helper for Proposition 6.6 [`prop:physical-height-transfer`]

`coordinateChangeReferenceCoordinate_testFunctionClause` states, verbatim:

```lean
theorem coordinateChangeReferenceCoordinate_testFunctionClause
 (L: StationaryErgodicLozengeLaw)
 (hMix: HmsosMixingLozengeLaw L)
 (hvar: HmsosDiagonalHeightSecondMoment L)
 (K: Set DiagonalPoint) (hK: IsCompact K)
 (Ctest: ℝ) (hCtest: 0 < Ctest):
 Matrix.det (coordinateChangeReferenceMatrix L) = lozengeOrientationDensity L 2 ∧
 ∃ Cloc: ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
 Filter.Tendsto
 (fun n: ℕ => ((L.measure.restrict physicalPalmSection).real
 (coordinateChangeReferenceCoordinateSuccessEvent L K
 ⟨n + 1, Nat.succ_pos n⟩ Ctest ε)) /
 lozengeOrientationDensity L 2)
 atTop (𝓝 1)
```

- The stationary mixing diagonal law with positive densities is `L` and `hMix`.
- The horizontal-face-conditioned physical law is the restriction to `physicalPalmSection`.
- The height-moment premise is `hvar: HmsosDiagonalHeightSecondMoment L`, an expanded form of the
 moment hypothesis of Proposition 6.6 [`prop:physical-height-transfer`] (see its docstring).
- The matrix `A=I-eαᵀ`, with `α=(ρ₁,ρ₂)`, is `coordinateChangeReferenceMatrix`; the first
 conjunct gives the source identity `det A=ρ₃`.
- `K`, `hK`, `Ctest`, and `hCtest` encode the fixed compact support and bounded `C¹` test family.
- `coordinateChangeReferenceCoordinateSuccessEvent` states that the frozen centered physical
 pairing minus the diagonal integral `X_k(F∘A)` is smaller than `ε`, uniformly over the family.
- The normalized conditional Palm mass of this event tends to one, which is convergence in
 probability. The proof combines `st_cc_support` with the uniform `O(k⁻¹)` centering estimate.
- Source: §6.1 [`sec:quantitative-coordinate-change`]; the local negative-Sobolev conclusion is the
 separately represented extension step at §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
