-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3OneStep
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight

/-! # Vacuum shell bound from the actual C.3 two-source increment -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeUVWeight_zero_le_torusSteinerWeight
    {I : Type*} [Fintype I] [Nonempty I] (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (x : I → ℝ × ℝ) :
    nativeUVWeight 0 (referenceUV_toSquareTorus L ∘ x) ≤ referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold nativeUVWeight referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  simp only [Function.comp_def, zero_mul, Real.exp_zero, mul_one]
  apply ENNReal.ofReal_le_ofReal
  have hweight (s : Finset (ReferenceUVSquareTorus L)) (hs : s.Nonempty) :
      (1 + Metric.diam (s : Set (ReferenceUVSquareTorus L)))^2 ≤
        (1 + Metric.diam (s : Set (ReferenceUVSquareTorus L)))^2 *
          Real.exp (2*κ*referenceUV_steinerLength s) :=
    le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp
      (mul_nonneg (mul_nonneg (by norm_num) hκ) (referenceUV_steinerLength_nonneg s hs)))
  refine le_trans ?_ (hweight _ (Finset.univ_nonempty.image _))
  apply le_of_eq
  apply congrArg (fun s : Finset (ReferenceUVSquareTorus L) =>
    (1 + Metric.diam (s : Set (ReferenceUVSquareTorus L)))^2)
  apply Finset.ext
  intro y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- On every canonical interior shell the per-area vacuum series is
bounded by the two-source estimate with one extra coupling factor. -/
theorem nativeUVC3TopVacuumInteriorShellSeries_le_of_twoSource
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (κ vInf : ℝ) (hκ : 0 ≤ κ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (hvInf : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ vInf)
    (γ B : ℝ≥0∞)
    (hB : (∑' r, γ^r * nativeUVFamilyMass (f := 0) (m := 2)
      (referenceUV_torusSteinerWeight L κ)
      (fun χ α => nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr 1) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 1))) ≤ B) :
    (∑' r, γ^r * nativeUVC3TopScalarShellMass L width hL hw top κ h M 0 r) ≤
      2 * ENNReal.ofReal vInf * γ * B := by
  have H := nativeUVC3TopVacuumShellSeries_le_of_twoSource L width hL hw top h M
    (hM.trans (Nat.le_succ M)) 0 vInf le_rfl hv hev hvInf γ B
  have hs : h ≠ M+1 := by omega
  have hp : min h M = h := min_eq_left hM
  simp only [ite_eq_right hs, hp] at H
  refine H ((ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans hB)
  unfold nativeUVFamilyMass
  exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
    lintegral_mono (nativeUVWeight_zero_le_torusSteinerWeight L κ hκ)

/-- The normalized one-shell bound supplies the zero-source vacuum
estimate on the same width, upper cutoff and ordinary interior shell. -/
theorem nativeUVC3Input_vacuumInteriorStep_of_shellBudget
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (vInf : ℝ) (hvInf : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ vInf)
    (κ ε b C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    (hreserve : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass := nativeUVC3TopSteinerInputMass L width hL hw top M h κ
      (referenceUV_fermionFugacity ε h)
    let T := referenceUV_uvNormScale h *
      referenceUV_uvJointMass γ (referenceUV_sourceFugacity b h) mass
    lam*T ≤ 1 →
    (∑' r, γ^r * nativeUVC3TopScalarShellMass L width hL hw top κ h M 0 r) ≤
      2 * ENNReal.ofReal vInf * γ * (ENNReal.ofReal (b⁻¹^2) *
        ((1/32 : ℝ≥0∞) * T + lam * T^2 / 2)) := by
  intro lam mass T hT
  have H := nativeUVC3Input_oneStep_of_shellBudget L width hL hw hL₁ top M h hh hM hv
    κ ε b C hκ hε hb hC hreserve hEdge γ hT
  have H₂ := H.2 2 1
  have hz : (2 : ℤ) - (2 : ℕ) = 0 := by norm_num
  simp only [hz, mul_zero, zpow_zero, mul_one] at H₂
  exact nativeUVC3TopVacuumInteriorShellSeries_le_of_twoSource L width hL hw top M h hM κ vInf
    hκ hv hev hvInf γ _ H₂

end TiltedIsing.Impl.Reference
