-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.GeneralFamilyNativeInfraredCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # The physical covariance variation before incoming field conversion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped BigOperators

/-- A complex line through the supplied ratio prefix. -/
@[expose] def physicalItem4RatioLine (z dz : ℕ → ℂ) (t : ℂ) (i : ℕ) : ℂ :=
  z i + t * dz i

/-- Variation of the earlier normalization, measured relative to its value. -/
@[expose] noncomputable def physicalItem4PriorNormalizationTangent
    (z dz : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, dz (i+1) / (1+z (i+1))

/-- Differentiate the actual cumulative product of the earlier field ratios.
The initial ratio at index zero is absent from this product. -/
theorem physicalItem4_priorNormalization_hasDerivAt_of_guards
    (z dz : ℕ → ℂ) (n : ℕ) (hζ : ∀ i ≤ n, 1 + z i ≠ 0) :
    HasDerivAt (fun t : ℂ => criticalComplexCumulativeNormalization
      (physicalItem4RatioLine z dz t) n)
      (criticalComplexCumulativeNormalization z n *
        physicalItem4PriorNormalizationTangent z dz n) 0 := by
  induction n with
  | zero =>
    simpa only [criticalComplexCumulativeNormalization, physicalItem4PriorNormalizationTangent,
      Finset.range_zero, Finset.sum_empty, mul_zero] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | succ n ih =>
    let Z (t : ℂ) := criticalComplexCumulativeNormalization (physicalItem4RatioLine z dz t) n
    let a := physicalItem4PriorNormalizationTangent z dz n
    have hz : physicalItem4RatioLine z dz 0 = z := by
      funext i
      simp [physicalItem4RatioLine]
    have hZ : Z 0 = criticalComplexCumulativeNormalization z n :=
      congrArg (fun u => criticalComplexCumulativeNormalization u n) hz
    have hh : HasDerivAt
        (fun t : ℂ => 1 + physicalItem4RatioLine z dz t (n+1)) (dz (n+1)) 0 := by
      simpa only [physicalItem4RatioLine, id_eq, one_mul, add_assoc] using
        (((hasDerivAt_id (0 : ℂ)).mul_const (dz (n+1))).const_add (1+z (n+1)))
    have h := (ih (fun i hi => hζ i (hi.trans (Nat.le_succ n)))).mul hh
    rw [physicalItem4PriorNormalizationTangent, Finset.sum_range_succ,
      criticalComplexCumulativeNormalization]
    change HasDerivAt (fun t : ℂ => Z t * (1+physicalItem4RatioLine z dz t (n+1))) _ 0
    refine h.congr_deriv ?_
    change criticalComplexCumulativeNormalization z n * a *
        (1+physicalItem4RatioLine z dz 0 (n+1)) + Z 0 * dz (n+1) = _
    rw [hZ]
    simp only [physicalItem4RatioLine, zero_mul, add_zero]
    let N := criticalComplexCumulativeNormalization z n
    let c := 1+z (n+1)
    let dc := dz (n+1)
    change N*a*c + N*dc = N*c*(a + dc/c)
    have hcancel : c*(dc/c) = dc := by
      field_simp [show c ≠ 0 from hζ (n+1) le_rfl]
    rw [mul_add (N*c) a (dc/c), mul_assoc N c (dc/c), hcancel]
    ring

/-- The actual old-unit dispersion denominator from the physical running
multiplier (§5.4.2 [`sec:critical-flow`] onward). The scale of its curvature is the
product through the previous shell. -/
@[expose] noncomputable def physicalItem4OldDenominator (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let L := linearDispersion A.shell w q
  let E := localDispersion A.shell w q - L
  (1 + z k * (nativeAdaptedInfraredCutoff A k q : ℂ)) * L +
    E / criticalComplexCumulativeNormalization z (k-1)

/-- Physical shell multiplier in the previous field units. -/
@[expose] noncomputable def physicalItem4OldMultiplier (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (nativeAdaptedInfraredShell A k q : ℂ) / physicalItem4OldDenominator A k z w q

/-- The tangent includes the change of the curvature divisor along the
entire earlier ratio prefix, in addition to the current ratio. -/
@[expose] noncomputable def physicalItem4OldMultiplierTangent (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z dz : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let L := linearDispersion A.shell w q
  let E := localDispersion A.shell w q - L
  let Z := criticalComplexCumulativeNormalization z (k-1)
  let dD := dz k * (nativeAdaptedInfraredCutoff A k q : ℂ) * L -
    (E / Z) * physicalItem4PriorNormalizationTangent z dz (k-1)
  (-(nativeAdaptedInfraredShell A k q : ℂ)) * dD / (physicalItem4OldDenominator A k z w q)^2

/-- The production Taylor multiplier applies the incoming field conversion
to exactly this old-unit multiplier. -/
theorem physicalItem4_multiplier_eq_incoming_times_old
    (A : AdaptedInfraredCutoffData) (k : ℕ) (h : Hist k) (w : Fin 2) (q : ℝ × ℝ) :
    (physicalKernelChart A false).mult k h w q =
      (1 + physicalShellRatio h k) * physicalItem4OldMultiplier A k (physicalShellRatio h) w q := by
  rfl

/-- Differentiate in the previous field units. At a momentum outside the
shell support the multiplier and its variation are both zero. -/
theorem physicalItem4_oldMultiplier_hasDerivAt_of_guards
    (A : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (z dz : ℕ → ℂ) (hζ : ∀ i ≤ k-1, 1 + z i ≠ 0)
    (hD : nativeAdaptedInfraredShell A k q ≠ 0 →
      physicalItem4OldDenominator A k z w q ≠ 0) :
    HasDerivAt (fun t : ℂ => physicalItem4OldMultiplier A k
      (physicalItem4RatioLine z dz t) w q) (physicalItem4OldMultiplierTangent A k z dz w q) 0
    := by
  by_cases hcut : nativeAdaptedInfraredShell A k q = 0
  · simpa only [physicalItem4OldMultiplier, physicalItem4OldMultiplierTangent, hcut,
      Complex.ofReal_zero, neg_zero, zero_mul, zero_div] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  let L := linearDispersion A.shell w q
  let E := localDispersion A.shell w q - L
  let χ : ℂ := nativeAdaptedInfraredCutoff A k q
  let f : ℂ := nativeAdaptedInfraredShell A k q
  let Z := criticalComplexCumulativeNormalization z (k-1)
  let T := physicalItem4PriorNormalizationTangent z dz (k-1)
  let dD := dz k * χ * L - (E/Z) * T
  have hline : physicalItem4RatioLine z dz 0 = z := by
    funext i
    simp [physicalItem4RatioLine]
  have hZ (n : ℕ) (hn : n ≤ k-1) : criticalComplexCumulativeNormalization z n ≠ 0 := by
    induction n with
    | zero => simp [criticalComplexCumulativeNormalization]
    | succ n ih =>
      exact mul_ne_zero (ih (Nat.le_of_succ_le hn)) (hζ _ hn)
  have hZ₀ : Z ≠ 0 := hZ (k-1) le_rfl
  have hc : HasDerivAt (fun t : ℂ => physicalItem4RatioLine z dz t k) (dz k) 0 := by
    simpa only [physicalItem4RatioLine,id_eq,one_mul] using
      (((hasDerivAt_id (0 : ℂ)).mul_const (dz k)).const_add (z k))
  have hL := (((hc.mul_const χ).const_add 1).mul_const L)
  have hE := (hasDerivAt_const (0 : ℂ) E).fun_div
    (physicalItem4_priorNormalization_hasDerivAt_of_guards z dz (k-1) hζ)
    (by rwa [hline])
  have hden : HasDerivAt (fun t : ℂ => physicalItem4OldDenominator A k
      (physicalItem4RatioLine z dz t) w q) dD 0 := by
    refine (hL.add hE).congr_deriv ?_
    rw [hline]
    change dz k * χ * L + (0 * Z - E * (Z * T)) / Z^2 = dD
    dsimp only [dD]
    field_simp [hZ₀]
    ring
  have h := (hasDerivAt_const (0 : ℂ) f).fun_div hden (by rw [hline]; exact hD hcut)
  refine h.congr_deriv ?_
  rw [hline]
  change (0 * physicalItem4OldDenominator A k z w q - f*dD) /
    (physicalItem4OldDenominator A k z w q)^2 = (-f*dD) /
    (physicalItem4OldDenominator A k z w q)^2
  simp

/-- Differentiate the incoming field conversion separately. The outgoing
beta normalization uses the next reference ratio and does not enter here. -/
theorem physicalItem4_incomingMultiplier_hasDerivAt_of_guards
    (A : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (z dz : ℕ → ℂ) (hζ : ∀ i ≤ k-1, 1 + z i ≠ 0)
    (hD : nativeAdaptedInfraredShell A k q ≠ 0 →
      physicalItem4OldDenominator A k z w q ≠ 0) :
    HasDerivAt (fun t : ℂ => (1 + physicalItem4RatioLine z dz t k) *
      physicalItem4OldMultiplier A k (physicalItem4RatioLine z dz t) w q)
      (dz k * physicalItem4OldMultiplier A k z w q +
        (1 + z k) * physicalItem4OldMultiplierTangent A k z dz w q) 0 := by
  have hζ' : HasDerivAt (fun t : ℂ => 1 + physicalItem4RatioLine z dz t k) (dz k) 0 := by
    simpa only [physicalItem4RatioLine,id_eq,one_mul,add_assoc] using
      (((hasDerivAt_id (0 : ℂ)).mul_const (dz k)).const_add (1+z k))
  have hzero : physicalItem4RatioLine z dz 0 = z := by
    funext i
    simp [physicalItem4RatioLine]
  simpa only [hzero] using hζ'.fun_mul (physicalItem4_oldMultiplier_hasDerivAt_of_guards A k w q z dz hζ hD)

/-- Vary only the older ratio at shell one and observe shell two.
The physical curvature term makes the derivative nonzero on every
nonzero-curvature momentum of the supported shell with a nonzero denominator. -/
theorem physicalItem4_olderRatio_regression_of_nonzero_curvature
    (A : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ)
    (hcut : nativeAdaptedInfraredShell A 2 q ≠ 0)
    (hE : localDispersion A.shell w q - linearDispersion A.shell w q ≠ 0)
    (hD : physicalItem4OldDenominator A 2 (fun _ => 0) w q ≠ 0) :
    let z : ℕ → ℂ := fun _ => 0
    let dz : ℕ → ℂ := fun i => if i = 1 then 1 else 0
    let b := (nativeAdaptedInfraredShell A 2 q : ℂ) *
      (localDispersion A.shell w q - linearDispersion A.shell w q) /
      (physicalItem4OldDenominator A 2 z w q)^2
    dz 2 = 0 ∧ HasDerivAt (fun t : ℂ => physicalItem4OldMultiplier A 2
      (physicalItem4RatioLine z dz t) w q) b 0 ∧ b ≠ 0
    := by
  intro z dz b
  refine ⟨by simp [dz],?_,?_⟩
  · have hd := physicalItem4_oldMultiplier_hasDerivAt_of_guards A 2 w q z dz
      (by intro i _; simp [z]) (fun _ => hD)
    refine hd.congr_deriv ?_
    simp [physicalItem4OldMultiplierTangent, physicalItem4PriorNormalizationTangent,
      criticalComplexCumulativeNormalization, z, dz, b]
    ring
  · exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hcut) hE) (pow_ne_zero 2 hD)

/-- The old-unit multiplier gives the chart's actual old-unit pairing,
including its signed Fourier jets. The incoming ratio is divided out once. -/
theorem physicalItem4_oldUnitPair_eq_multiplier
    (A : AdaptedInfraredCutoffData) (k : ℕ) (h : Hist k)
    (hz : 1 + KernelChart.z h ≠ 0) :
    (physicalKernelChart A false).oldUnitPair h =
      sourceRGShellPairing (physicalNativeShellChart A)
        (physicalItem4OldMultiplier A k (physicalShellRatio h)) := by
  let D := physicalKernelChart A false
  let c := (1 + KernelChart.z h)⁻¹
  let f := D.mult k h
  let g := physicalItem4OldMultiplier A k (physicalShellRatio h)
  have hm (w : Fin 2) (q : ℝ × ℝ) : c * f w q = g w q := by
    change c * (physicalKernelChart A false).mult k h w q = _
    rw [physicalItem4_multiplier_eq_incoming_times_old, physicalShellRatio_at_last]
    change c * ((1 + KernelChart.z h) * g w q) = g w q
    rw [← mul_assoc, show c * (1 + KernelChart.z h) = 1 from inv_mul_cancel₀ hz,one_mul]
  have hj (m n : JetMultiIndex) (w : Fin 2) (x : Pt) :
      c * jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (f v)) m n w x =
        jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v)) m n w x := by
    unfold jetShellMultiplierJets
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      simp only [jetShellInverseDensity]
      rw [← hm w (q.re,q.im)]
      ring
  apply jetPropagatorMark_pairing_ext
  funext l m
  change c * jetKernelOneStepShellPairing _ l m = jetKernelOneStepShellPairing _ l m
  unfold jetKernelOneStepShellPairing
  split_ifs
  · exact hj _ _ _ _
  · ring

end TiltedIsing.Impl.RG.Packet3
