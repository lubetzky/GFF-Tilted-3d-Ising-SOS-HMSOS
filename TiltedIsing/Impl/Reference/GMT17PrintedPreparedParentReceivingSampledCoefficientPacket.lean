-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketSupport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildRestore
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedSampledCharge
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import Mathlib.Tactic

/-! # Packets realizing the original point sampler on the preceding ball -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped ContDiff

private theorem samplingRadius_succ_double (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) :
    2 * chartCellSamplingRadius D (j + 1) = chartCellSamplingRadius D j := by
  rw [preparedParent_samplingRadius_eq_folded D (by omega : 1 ≤ j + 1),
    preparedParent_samplingRadius_eq_folded D hj, pow_succ]
  ring

private noncomputable def coefficientDensity (D : InfraredShellData) (j : ℕ)
    (x : Position) (p : Momentum) : ℂ :=
  jetCircularSamplingCutoff (chartCellSamplingRadius D (j + 1)) p *
    Complex.exp (-(Complex.I * (momentumPairing p (realPosition x) : ℂ)))

private theorem coefficientDensity_smooth (D : InfraredShellData) (j : ℕ) (x : Position) :
    ContDiff ℝ ∞ (coefficientDensity D j x) := by
  unfold coefficientDensity
  apply ContDiff.mul
  · unfold jetCircularSamplingCutoff
    exact (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
      (contDiff_id.const_smul _)
  · have hp : ContDiff ℝ ∞ (fun q => (momentumPairing q (realPosition x) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))
    exact Complex.contDiff_exp.comp ((contDiff_const.mul hp).neg)

private theorem coefficientDensity_supported (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (x : Position) (p : Momentum) (hp : coefficientDensity D j x p ≠ 0) :
    momentumNorm p < chartCellSamplingRadius D j := by
  rw [← samplingRadius_succ_double D hj]
  let R := chartCellSamplingRadius D (j + 1)
  have hR : 0 < R := chartCellSamplingRadius_pos D (j + 1)
  by_contra! h
  have he : momentumNorm (R⁻¹ • p) = R⁻¹ * momentumNorm p := by
    rw [← jetComplexCoordinates_norm, ← jetComplexCoordinates_norm p]
    have hc : (⟨(R⁻¹ • p).1, (R⁻¹ • p).2⟩ : ℂ) = R⁻¹ • (⟨p.1,p.2⟩ : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hz : 2 ≤ momentumNorm (R⁻¹ • p) := by
    rw [he, inv_mul_eq_div, le_div_iff₀ hR]
    exact h
  exact hp (by simp [coefficientDensity, jetCircularSamplingCutoff, R,
    infraredExternalCutoffProfile_zero _ hz])

/-- The full sampling stencil at a specified chart site is a smooth
packet on the preceding positive shell. Its density uses the
sampling cutoff multiplied by the character of the chosen site. -/
noncomputable def printedPreparedCoefficientPacket (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (x : Position) : Packet j :=
  preparedParentPacketOfCellDensity D hj (coefficientDensity D j x)
    (coefficientDensity_smooth D j x) (coefficientDensity_supported D hj x)

/-- Evaluating the preceding-shell packet at a fractional cell site
recovers the sampled row at the specified integer site. -/
theorem printedPreparedCoefficientPacket_value (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (α : Fin 4) (x : Position) (y : ℂ) :
    (preparedParentCellPacket D (printedPreparedCoefficientPacket D hj x) α).value y =
      preparedParentCellSample (chartCellSamplingRadius D (j + 1)) y ![x.1, x.2] := by
  let b := printedPreparedCoefficientPacket D hj x
  have h := JetLowFunction.ofSmoothDensity_jet_value (chartCellSamplingRadius D j) α
    (preparedParentCellDensity b) (preparedParentCellDensity_smooth b)
    (preparedParentCellDensity_zero D hj b) JetMultiIndex.zero y
  simp only [JetLowFunction.jet_zero, jetDerivativePolynomial_zero, mul_one] at h
  change (preparedParentCellPacket D b α).value y = _
  rw [preparedParentCellPacket, h]
  unfold b printedPreparedCoefficientPacket
  rw [preparedParentCellDensity_packetOfCellDensity]
  unfold preparedParentCellSample shellInverseFourierInterpolation
  congr 2
  funext q
  simp only [coefficientDensity, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [momentumPairing, realPosition, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- The restored point test on these packets is the original real-coordinate
sampling row, including the translation phase. -/
theorem printedPreparedCoefficientPacket_restoredTest (D : InfraredShellData) {j n : ℕ}
    (hj : 1 ≤ j) (α : Fin n → Fin 4) (x : Fin n → Position)
    (t : Position) (i : Fin n) (u : Leg) :
    let q : Probe j n := ⟨α, fun k => printedPreparedCoefficientPacket D hj (x k)⟩
    preparedParentRestoredCellFieldTest D q t i (planeFieldAt u) =
      preparedParentSampledFastField D (j + 1) (α i)
        (printedFieldTranslate t (planeFieldAt u)) ![(x i).1, (x i).2] := by
  intro q
  let A := q.color i
  let b := q.packet i
  let L : PlaneField →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun v : Leg =>
    preparedParentCellSample (chartCellSamplingRadius D (j + 1))
      (preparedParentChargeCellSite A v.1) ![(x i).1, (x i).2]
  have he := cellCharge_linear_test_eq_at (preparedParentCellPacket D b A) t u
  have h := sampledInheritedPoint_chargeLinearTest D j A ![(x i).1, (x i).2] t u
  have hL : L = Finsupp.linearCombination ℂ (fun v : Leg =>
      let y := chartChargeCoordinate A v.1
      (preparedParentCellPacket D b A).value ⟨y.1, y.2⟩) := by
    apply Finsupp.basisSingleOne.ext
    intro v
    change L (planeFieldAt v) =
      (Finsupp.linearCombination ℂ (fun b' : Leg =>
        (preparedParentCellPacket D b A).value (preparedParentChargeCellSite A b'.1)))
          (planeFieldAt v)
    simpa only [L, planeFieldAt, Finsupp.linearCombination_single, one_smul]
      using (printedPreparedCoefficientPacket_value D hj A (x i)
        (preparedParentChargeCellSite A v.1)).symm
  rw [← hL] at he
  have hpoint := preparedParentCellPointTest_cellProbe D q i A u t
  have hrestore : preparedParentRestoredCellFieldTest D q t i (planeFieldAt u) =
      preparedParentCellPointTest (preparedParentCellPacket D b A) u t := by
    simpa only [A, b, preparedParentCellProbe, ite_true] using hpoint.symm
  exact hrestore.trans (he.symm.trans h)

end TiltedIsing.Impl.Reference.GMT17Printed
