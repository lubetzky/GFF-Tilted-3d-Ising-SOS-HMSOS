-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRoutedTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedTaylorJet
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import Mathlib.Tactic

/-! # The two-leg subtraction on the folded Taylor route -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped BigOperators Topology

/-- The two-leg retained factor consists of one white-site phase and a
constant line conversion. The loop Jacobian cancels at degree two. -/
theorem foldedTaylorWickFactor_quadratic (D : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : Momentum) :
    let c := (3 * D.shell.dStar.val / Real.pi : ℝ)
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    let L := (if w = 0 then Complex.I else -Complex.I) * (c : ℂ) / 2
    ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D)
      (jetQuadraticLabels w i) q) =
      Complex.exp (((chartCellMomentum q).1 : ℝ) * Complex.I) * L⁻¹ := by
  intro c J L
  let F := Complex.exp (((chartCellMomentum q).1 : ℝ) * Complex.I)
  have hF : F ≠ 0 := Complex.exp_ne_zero _
  have hphase : Complex.exp (((-chartCellMomentum q).1 : ℝ) * Complex.I) = F⁻¹ := by
    rw [show (-chartCellMomentum q).1 = -(chartCellMomentum q).1 by rfl, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg]
  have hJ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (abs_ne_zero.mpr (foldedCellToPhysicalFrequency D).toLinearEquiv.isUnit_det'.ne_zero))
  have hb : foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (jetBlackLabel w) q = 1 := by
    fin_cases w <;> rfl
  have hw : foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (jetWhiteLabel w) q =
      ((J : ℂ) * foldedTaylorPhysicalLineFactor D w q)⁻¹ := by
    fin_cases w <;> rfl
  rw [Fin.prod_univ_two]
  change (J : ℂ) * (foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (jetBlackLabel w) q *
    foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (jetWhiteLabel w) q) = F * L⁻¹
  rw [hb, hw, one_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]
  have he : foldedTaylorPhysicalLineFactor D w q = F⁻¹ * L := by
    unfold foldedTaylorPhysicalLineFactor
    rw [hphase]
    dsimp only [L, c]
    ring
  rw [he, mul_inv, inv_inv]

/-- On a common two-leg germ, the actual folded Taylor subtraction
transports the physical affine subtraction, including the constant term.
Here `K` and `U` may already be field-normalized by the same outgoing
ratio. The formula holds at every receiver momentum (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorLocalQuadratic_symbol_transport_of_germ
    (D : AdaptedInfraredCutoffData)
    (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hU : U.FiniteAt κ b t) (w : Fin 2) :
    let T := foldedCellToPhysicalMomentum D
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    let C (q : Momentum) :=
      (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D)
        (jetQuadraticLabels w i) q
    (∀ᶠ q in 𝓝 (0 : Momentum),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        C q * U.symbol 1 (jetQuadraticLabels w) (fun _ => T q)) →
    ∀ q : Momentum,
      preparedParentFoldedTaylorQuadraticLocal ((s : ℂ) * (K.localReadout s).nu w)
        ((K.localReadout s).slope w 0) ((K.localReadout s).slope w 1) q =
        C q * (JetKernel.localize D.shell.p t (U.localReadout t)).symbol 1 (jetQuadraticLabels w)
          (fun _ => T q) := by
  intro T J C h q
  let L := (((if w = 0 then Complex.I else -Complex.I) *
    ((3 * D.shell.dStar.val / Real.pi : ℝ) : ℂ)) / 2)⁻¹
  let E (p : Momentum) := Complex.exp (((chartCellMomentum p).1 : ℝ) * Complex.I)
  let G (p : Momentum) := U.symbol 1 (jetQuadraticLabels w) (fun _ => p)
  let F (p : Momentum) := L * G (T p)
  have hC (p : Momentum) : C p = E p * L := foldedTaylorWickFactor_quadratic D w p
  have hg : ∀ᶠ p in 𝓝 (0 : Momentum),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => p) = E p * F p := by
    filter_upwards [h] with p hp
    rw [hp, hC]
    exact mul_assoc _ _ _
  have hT : (T 0 : Momentum) = 0 := map_zero T
  have hG : HasFDerivAt G (fderiv ℝ G 0) 0 :=
    (hU.referenceQuadratic_differentiableAt hκ hb ht w).hasFDerivAt
  let T' := T.toContinuousLinearEquiv
  have hGT : HasFDerivAt G (fderiv ℝ G 0) (T 0) := by rw [hT]; exact hG
  have hF : HasFDerivAt F (L • (fderiv ℝ G 0).comp T'.toContinuousLinearMap) 0 := by
    simpa only [F, Function.comp_def, T'] using
      (hGT.comp (0 : Momentum) T'.toContinuousLinearMap.hasFDerivAt).const_mul L
  let d := L • (fderiv ℝ G 0).comp T'.toContinuousLinearMap
  have hmass : (s : ℂ) * (K.localReadout s).nu w = F 0 := by
    have hh := hg.self_of_nhds
    have hE : E 0 = 1 := by simp [E, chartCellMomentum]
    rw [hE, one_mul] at hh
    change (s : ℂ) * (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ)) = _
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
    exact hh
  have hv (i : Fin 2) : (K.localReadout s).slope w i =
      deriv (fun x : ℝ => E (x • jetMomentumBasis i) * F (x • jetMomentumBasis i)) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    have hline : Tendsto (fun x : ℝ => x • jetMomentumBasis i) (𝓝 (0 : ℝ)) (𝓝 (0 : Momentum)) := by
      have hc : Continuous (fun x : ℝ => x • jetMomentumBasis i) := by fun_prop
      simpa only [zero_smul] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact hline.eventually hg
  have hdir : fderiv ℝ G 0 (T q) =
      ((T q).1 : ℂ) * (U.localReadout t).slope w 0 +
        ((T q).2 : ℂ) * (U.localReadout t).slope w 1 := by
    have hvec : HasDerivAt (fun x : ℝ => x • T q) (T q) 0 := by
      simpa only [id, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (T q)
    have hG' : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • T q) := by
      simpa only [zero_smul] using hG
    exact (hG'.comp_hasDerivAt (0 : ℝ) hvec).deriv.symm.trans
      (hU.quadratic_symbolLine_deriv_eq_slope hκ hb ht w (T q))
  have hV : F 0 + d q =
      L * (JetKernel.localize D.shell.p t (U.localReadout t)).symbol 1 (jetQuadraticLabels w)
        (fun _ => T q) := by
    have hm : (t : ℂ) * (U.localReadout t).nu w = G 0 := by
      change (t : ℂ) * (G 0 / (t : ℂ)) = G 0
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')
    rw [JetKernel.localize_quadratic_symbol, hm, Fin.sum_univ_two]
    change L * G (T 0) + L * fderiv ℝ G 0 (T q) = _
    rw [hT, hdir]
    norm_num [jetMomentumCoordinate]
    ring
  rw [hmass, hv 0, hv 1, preparedParentFoldedTaylorQuadraticLocal_eq_phased_affine F d hF,
    hV, hC]
  exact (mul_assoc _ _ _).symm

/-- When the physical quadratic germ has a massless Dirac slope, the
two folded coordinate slopes recover its full complex scalar. This
uses the same determinant and white-site phase as the routed integral. -/
theorem foldedTaylorScalarReadout_eq_of_diracGerm
    (D : AdaptedInfraredCutoffData) (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p)
    (s t : ℝ) (b : ℂ)
    (hzero : U.symbol 1 (jetQuadraticLabels 0) 0 = 0)
    (hDirac : HasFDerivAt (fun q : Momentum => U.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (b • D.shell.differential 0) 0) :
    let T := foldedCellToPhysicalMomentum D
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    (∀ᶠ q in 𝓝 (0 : Momentum), K.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
      ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D)
        (jetQuadraticLabels 0 i) q) * U.symbol 1 (jetQuadraticLabels 0) (fun _ => T q)) →
    ((K.localReadout s).slope 0 0 + (K.localReadout s).slope 0 1) / (2 * Complex.I) =
      (U.localReadout t).slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) := by
  intro T J hg
  let c : ℝ := 3 * D.shell.dStar.val / Real.pi
  let L := (Complex.I * (c : ℂ) / 2)⁻¹
  let G (p : Momentum) := U.symbol 1 (jetQuadraticLabels 0) (fun _ => p)
  let F (p : Momentum) := L * G (T p)
  let E (p : Momentum) := Complex.exp (((chartCellMomentum p).1 : ℝ) * Complex.I)
  let T' := T.toContinuousLinearEquiv
  let d := L • (b • D.shell.differential 0).comp T'.toContinuousLinearMap
  have hT : (T 0 : Momentum) = 0 := map_zero T
  have hGT : HasFDerivAt G (b • D.shell.differential 0) (T 0) := hT.symm ▸ hDirac
  have hF : HasFDerivAt F d 0 := by
    simpa only [d, F, Function.comp_def, T'] using
      (hGT.comp (0 : Momentum) T'.toContinuousLinearMap.hasFDerivAt).const_mul L
  have hF₀ : F 0 = 0 := by
    dsimp only [F]
    rw [hT]
    change L * U.symbol 1 (jetQuadraticLabels 0) 0 = 0
    rw [hzero, mul_zero]
  have hK : ∀ᶠ q in 𝓝 (0 : Momentum),
      K.symbol 1 (jetQuadraticLabels 0) (fun _ => q) = E q * F q := by
    filter_upwards [hg] with q hq
    rw [hq, foldedTaylorWickFactor_quadratic]
    simp only [ite_true, E, F, L, c]
    ring
  have hv (i : Fin 2) : (K.localReadout s).slope 0 i = d (jetMomentumBasis i) := by
    have he : (K.localReadout s).slope 0 i =
        deriv (fun x : ℝ => E (x • jetMomentumBasis i) * F (x • jetMomentumBasis i)) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      have hline : Tendsto (fun x : ℝ => x • jetMomentumBasis i) (𝓝 (0 : ℝ)) (𝓝 (0 : Momentum)) := by
        have hc : Continuous (fun x : ℝ => x • jetMomentumBasis i) := by fun_prop
        simpa only [zero_smul] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact hline.eventually hK
    rw [he, (foldedTaylorQuadratic_hasDerivAt F d hF i).deriv, hF₀, mul_zero, zero_div, add_zero]
  have hvU : (U.localReadout t).slope 0 0 =
      b * linearDispersion D.shell 0 (jetMomentumBasis 0) := by
    let e := jetMomentumBasis 0
    have he : HasDerivAt (fun x : ℝ => x • e) e 0 := by
      simpa only [id, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e
    exact (hDirac.comp_hasDerivAt_of_eq 0 he (zero_smul ℝ e).symm).deriv
  have hne : linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := by
    intro hz
    have h : jetMomentumBasis 0 = (0 : Momentum) :=
      (D.shell.differential_bijective 0).1 (hz.trans (map_zero (D.shell.differential 0)).symm)
    simp [jetMomentumBasis] at h
  rw [hv 0, hv 1, ← map_add, hvU, mul_div_cancel_right₀ _ hne]
  have h12 : jetMomentumBasis 0 + jetMomentumBasis 1 = ((1, 1) : Momentum) := by
    norm_num [jetMomentumBasis]
  rw [h12]
  have hline : linearDispersion D.shell 0 (T (1, 1)) = -(c : ℂ) := by
    rw [D.linear_plus_coordinates]
    have ht : D.A (T (1, 1)) = (-c, 0) := by
      change D.A (D.A.symm (c • (-chartCellMomentum (1, 1)))) = _
      rw [D.A.apply_symm_apply]
      apply Prod.ext <;> simp [chartCellMomentum, Prod.smul_def]
    rw [ht]
    simp
  change L * (b * linearDispersion D.shell 0 (T (1, 1))) / (2 * Complex.I) = b
  rw [hline]
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos).ne'
  dsimp only [L]
  field_simp [hc, Complex.I_ne_zero]
  simp

end TiltedIsing.Impl.Reference.GMT17Printed
