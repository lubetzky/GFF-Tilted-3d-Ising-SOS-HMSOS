-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Compare the initial ordered charts through the full planar chart and
its zero-image slice. The two errors can use different rates at the
same positive receiving scale. -/
theorem sourcedStopped_initialComparison_of_zeroImageDecode
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ)
    {κ ρ s N cWind cTail rate Bwind Btail : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hN : 0 ≤ N)
    (hRate : 0 ≤ rate) (hWindRate : rate ≤ cWind) (hTailRate : rate ≤ cTail)
    (hBwind : 0 ≤ Bwind) (hBtail : 0 ≤ Btail)
    (seed full zeroImage initial : SourcedJetChart Γ)
    (hDecode : sourcedJetChartDecode Γ e 2 κ ρ s zeroImage =
      sourcedJetChartDecode Γ e 2 κ ρ s initial)
    (hWind : ‖seed - full‖ ≤ Bwind * Real.exp (-cWind * Real.sqrt (N * s)))
    (hTail : ‖full - zeroImage‖ ≤ Btail * Real.exp (-cTail * Real.sqrt (N * (2 * s)))) :
    ‖seed - initial‖ ≤ (Bwind + Btail) * Real.exp (-rate * Real.sqrt (N * s)) := by
  have hEq := sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs hDecode
  have hWindExp : Real.exp (-cWind * Real.sqrt (N * s)) ≤
      Real.exp (-rate * Real.sqrt (N * s)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hWindRate) (Real.sqrt_nonneg _))
  have hScaleExp : Real.exp (-cTail * Real.sqrt (N * (2 * s))) ≤
      Real.exp (-cTail * Real.sqrt (N * s)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (hRate.trans hTailRate))
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hN)
  have hTailExp : Real.exp (-cTail * Real.sqrt (N * s)) ≤
      Real.exp (-rate * Real.sqrt (N * s)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hTailRate) (Real.sqrt_nonneg _))
  rw [← hEq, add_mul]
  calc
    ‖seed - zeroImage‖ ≤ ‖seed - full‖ + ‖full - zeroImage‖ := by
      simpa only [dist_eq_norm] using dist_triangle seed full zeroImage
    _ ≤ _ := add_le_add (hWind.trans (mul_le_mul_of_nonneg_left hWindExp hBwind))
      (hTail.trans (mul_le_mul_of_nonneg_left (hScaleExp.trans hTailExp) hBtail))

/-- The finite exterior readout discards ordered coefficients past its
degree cap, even at positive chart weights. -/
theorem sourcedJetChartPolynomial_not_injective
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (cap : ℕ) (wave : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace d) :
    ¬ Function.Injective (sourcedJetChartPolynomial Γ e κ ρ s cap wave) := by
  let u := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs cap (fun _ _ => 1)
  have hDecode := sourcedJetChartOfDegree_decode Γ e 2 κ ρ s hρ hs cap (fun _ _ => 1)
  have hRead : sourcedJetChartPolynomial Γ e κ ρ s cap wave u = 0 := by
    change sourcedJetChartDecode Γ e 2 κ ρ s u = _ at hDecode
    simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk, hDecode]
    apply Finset.sum_eq_zero
    intro n _
    have hne : cap ≠ n.val := (Nat.ne_of_lt n.isLt).symm
    simp only [sourcedJetRowsOfDegree, dite_eq_right hne, Pi.zero_apply, zero_div, zero_smul,
      Finset.sum_const_zero]
  intro hinj
  have hu : u = 0 := hinj (hRead.trans (map_zero _).symm)
  have hCoeff := congrFun (congrFun (congrFun hDecode cap)
    (fun _ => (0, JetMultiIndex.zero))) (fun _ => 0)
  rw [show sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs cap (fun _ _ => 1) = 0 from hu] at hCoeff
  have h : (0 : ℂ) = 1 := by
    simpa only [sourcedJetChartDecode, lp.coeFn_zero, Pi.zero_apply, zero_div,
      sourcedJetRowsOfDegree, dite_eq_left True.intro] using hCoeff
  exact zero_ne_one h

end TiltedIsing.Impl.RG.Packet3
