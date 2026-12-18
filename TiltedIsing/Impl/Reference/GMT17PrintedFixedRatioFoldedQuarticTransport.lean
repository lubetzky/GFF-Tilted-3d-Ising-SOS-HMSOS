-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRoutedTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLocalSupport
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import Mathlib.Tactic

/-! # The local quartic in the folded Taylor route -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators ENNReal

/-- The external-weight factor in the routed matching, evaluated on the
ordered quartic. The retained phase is the same one carried by the printed
local vertex (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorWickFactor_quartic (D : AdaptedInfraredCutoffData)
    (q : Fin 4 → Momentum) (u : ℂ) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) i (q i)) *
      ((Δ : ℂ) * u) = (2 * u) * ∏ i, foldedTaylorLegPhase i (q i) := by
  intro Δ J
  let c : ℝ := 3 * D.shell.dStar.val / Real.pi
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos).ne'
  have hJ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (abs_ne_zero.mpr (foldedCellToPhysicalFrequency D).toLinearEquiv.isUnit_det'.ne_zero))
  let E (p : Momentum) : ℂ := Complex.exp (((chartCellMomentum p).1 : ℝ) * Complex.I)
  have he (p : Momentum) :
      Complex.exp (((-chartCellMomentum p).1 : ℝ) * Complex.I) = (E p)⁻¹ := by
    rw [show (-chartCellMomentum p).1 = -(chartCellMomentum p).1 by rfl, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg]
  have h₁ : foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) 1 (q 1) =
      E (q 1) / ((J : ℂ) * (Complex.I * (c : ℂ) / 2)) := by
    change ((J : ℂ) *
      (Complex.exp (((-chartCellMomentum (q 1)).1 : ℝ) * Complex.I) / 2 *
        (Complex.I * (c : ℂ))))⁻¹ = _
    rw [he]
    field_simp [hJ, hc, Complex.I_ne_zero, E, Complex.exp_ne_zero]
  have h₃ : foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) 3 (q 3) =
      E (q 3) / ((J : ℂ) * (-Complex.I * (c : ℂ) / 2)) := by
    change ((J : ℂ) *
      (Complex.exp (((-chartCellMomentum (q 3)).1 : ℝ) * Complex.I) / 2 *
        (-Complex.I * (c : ℂ))))⁻¹ = _
    rw [he]
    field_simp [hJ, hc, Complex.I_ne_zero, E, Complex.exp_ne_zero]
  have hJ' : (J : ℂ)⁻¹ = (|(foldedCellToPhysicalMomentum D).toLinearMap.det| : ℝ) := by
    simp only [J, foldedCellToPhysicalFrequency_abs_det, Complex.ofReal_inv, inv_inv]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, h₁, h₃]
  norm_num [foldedTaylorWickLegFactor, foldedTaylorLegPhase, E]
  rw [← neg_mul]
  change ((J : ℂ) * ((E (q 1) / ((J : ℂ) * (Complex.I * (c : ℂ) / 2))) *
      (E (q 3) / ((J : ℂ) * (-Complex.I * (c : ℂ) / 2))))) * ((Δ : ℂ) * u) =
    2 * u * (E (q 1) * E (q 3))
  calc
    _ = ((J : ℂ)⁻¹ / ((Complex.I * (c : ℂ) / 2) * (-Complex.I * (c : ℂ) / 2)) *
      ((Δ : ℂ) * u)) * (E (q 1) * E (q 3)) := by
        field_simp [hJ, hc, Complex.I_ne_zero]
    _ = _ := by
      rw [hJ', foldedTaylorJacobian_quartic_units D u]

/-- The phased printed quartet has its exact symbol on the entire closed
receiving plateau. Thus the same formula covers fast children, exterior
tests, and the inherited subtraction at the receiving shell. -/
theorem preparedParentPrintedQuarticKernel_symbol_onPlateau (D : InfraredShellData)
    (l : ℕ) (w : ℂ) (q : Fin 4 → Momentum)
    (hq : ∀ i, momentumNorm (q i) ≤ chartCellSamplingRadius D l) :
    (preparedParentPrintedQuarticKernel D l w).symbol 3 id q =
      w / 2 * ∏ i, foldedTaylorLegPhase i (q i) := by
  obtain ⟨_, κ, _, hκ, H⟩ := preparedParentCarryKernel_normAt_le
  let s := infraredScale D l
  let d := chartCellSamplingRadius D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hd : 0 < d := chartCellSamplingRadius_pos D l
  have hdπ : d < Real.pi / 2 := chartCellSamplingRadius_lt D l
  have hsd : s ≤ d := (show s ≤ 2 * s by linarith).trans (le_max_left _ _)
  have hK : (preparedParentCarryKernel d w).FiniteAt κ 1 s :=
    (H d hd hdπ.le s 1 hs.le hsd w).trans_lt ENNReal.ofReal_lt_top
  have hL : (jetLocalQuartic chartCellFermi (w / 2)).FiniteAt κ 1 s :=
    (jetLocalQuartic_normAt_le _ _ κ 1 s hs).trans_lt ENNReal.ofReal_lt_top
  change ((jetLocalQuartic chartCellFermi (w / 2)).add (preparedParentCarryKernel d w)).symbol 3 id q = _
  rw [hL.symbol_add hK hκ.le one_pos hs, jetLocalQuartic_symbol,
    preparedParentCarryKernel_symbol d hd (by linarith) w q (hq 1) (hq 3)]
  have hp : (∏ i, foldedTaylorLegPhase i (q i)) =
      Complex.exp ((preparedParentCarryPhase q : ℂ) * Complex.I) := by
    simp only [Fin.prod_univ_four, foldedTaylorLegPhase]
    norm_num [preparedParentCarryPhase, Prod.fst_neg]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hp]
  unfold preparedParentCarryTransport
  ring

/-- The two local vertices match on the ordered quartet with physical
input `Δ * u` and folded weight `4 * u`. The identity is complex-linear
and applies to the negative inherited local coefficient as well. -/
theorem foldedTaylorLocalQuartic_symbol_transport (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) (l : ℕ) (u : ℂ) (q : Fin 4 → Momentum)
    (hq : ∀ i, momentumNorm (q i) ≤ chartCellSamplingRadius E l) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    (preparedParentPrintedQuarticKernel E l (4 * u)).symbol 3 id q =
      ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) i (q i)) *
        (jetLocalQuartic D.shell.p ((Δ : ℂ) * u)).symbol 3 id (foldedCellToPhysicalMomentum D ∘ q) := by
  intro Δ J
  rw [preparedParentPrintedQuarticKernel_symbol_onPlateau E l _ q hq,
    jetLocalQuartic_symbol, foldedTaylorWickFactor_quartic D q u]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
