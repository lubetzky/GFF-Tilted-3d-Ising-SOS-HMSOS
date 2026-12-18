-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondShell
import all TiltedIsing.Impl.Reference.GMT17NativeChartCentered
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The quadratic gain of the checkerboard kinetic discrepancy

For GMT17 (6.10), (6.17), and (6.21), the folded and centered stencils
have the same first jet in the cell's coordinates. Their difference
on the conserving pair is bounded by a quadratic momentum weight.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private def axisCoordinate (a : Fin 2) (q : ℝ × ℝ) : ℝ :=
  if a = 0 then q.1 else q.2

private theorem chartSineSlope_hasSum (p : Fin 2 → ℝ × ℝ)
    (w ω a : Fin 2) (q : ℝ × ℝ) :
    HasSum (fun r : Position =>
      (sineSlope p w a).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
        positionCharacter (-q) r)
      (if w = ω then (Real.sin (axisCoordinate a q) : ℂ) else 0) := by
  have h := chartSineSlope_diagonal_hasSum p w ω a (axisCoordinate a q)
  refine h.congr_fun fun r => ?_
  have hv : jetQuadraticWord ω JetMultiIndex.zero =
      fun i => (jetQuadraticLabels ω i, JetMultiIndex.zero) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, chartSineSlope_ordered]
  by_cases hw : w = ω
  · rw [ite_eq_left ⟨hw, rfl⟩]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    split_ifs with hr hm
    · rw [hr]
      congr 1
      fin_cases a <;> simp [chartCenteredAxis, axisCoordinate, positionCharacter]
    · rw [hm]
      congr 1
      fin_cases a <;> simp [chartCenteredAxis, axisCoordinate, positionCharacter]
    · simp
  · simp [hw]

private theorem chartCenteredKinetic_sum (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) (ω : Fin 2) (q : ℝ × ℝ) :
    (∑' r : Position,
      (D.kin j z).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
        positionCharacter (-q) r) =
      z * D.unitJet ω 0 * (Real.sin q.1 : ℂ) + z * D.unitJet ω 1 * (Real.sin q.2 : ℂ) := by
  have hlocal (r : Position) :
      (JetKernel.localize D.p (infraredScale D.shell j) ⟨fun _ => 0, fun _ _ => 0, 0⟩).value
        2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] = 0 := by
    simp [JetKernel.localize, JetKernel.finSum, JetKernel.add, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
  let F (wa : Fin 2 × Fin 2) (r : Position) :=
    (z * D.unitJet wa.1 wa.2) *
      ((sineSlope D.p wa.1 wa.2).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
        positionCharacter (-q) r)
  have hs (wa : Fin 2 × Fin 2) := (chartSineSlope_hasSum D.p wa.1 ω wa.2 q).mul_left
    (z * D.unitJet wa.1 wa.2)
  calc
    _ = ∑' r, ∑ wa, F wa r := by
      apply tsum_congr
      intro r
      simp only [KernelChart.kin, KernelChart.embed, hD, JetKernel.add, JetKernel.finSum,
        JetKernel.smul, hlocal, zero_add, Finset.sum_mul, F, mul_assoc]
    _ = ∑ wa : Fin 2 × Fin 2, z * D.unitJet wa.1 wa.2 *
        (if wa.1 = ω then (Real.sin (axisCoordinate wa.2 q) : ℂ) else 0) := by
      rw [Summable.tsum_finsetSum (fun wa _ => (hs wa).summable)]
      exact Finset.sum_congr rfl (fun wa _ => (hs wa).tsum_eq)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      fin_cases ω <;> simp [Fin.sum_univ_two, axisCoordinate]

/-- The existing sine insertion on the full conserving momentum pair. -/
theorem chartCenteredKinetic_symbol_of_sine (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) (ω : Fin 2) (q : ℝ × ℝ) :
    (D.kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
      z * D.unitJet ω 0 * (Real.sin q.1 : ℂ) + z * D.unitJet ω 1 * (Real.sin q.2 : ℂ) := by
  classical
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · have hw : (fun i => (jetQuadraticLabels ω i, JetMultiIndex.zero)) =
        jetQuadraticWord ω JetMultiIndex.zero := by
      funext i
      fin_cases i <;> rfl
    simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one, hw]
    let F (x : Fin 2 → Position) :=
      (D.kin j z).value 2 (jetQuadraticWord ω JetMultiIndex.zero) x *
        Complex.exp (Complex.I * ∑ i, (jetLabelSign (jetQuadraticLabels ω i) : ℂ) *
          (momentumPairing q (rgIntegerDisplacement (x i)) : ℂ))
    change (∑' x : RGAnchoredPositionTuple 1, F x.val) = _
    rw [jetQuadratic_tsum_to_lattice, ← chartCenteredKinetic_sum D hD]
    apply tsum_congr
    intro r
    unfold F positionCharacter
    congr 2
    fin_cases ω <;>
      simp [Fin.sum_univ_two, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign,
        momentumPairing, rgIntegerDisplacement] <;> ring
  · intro m _ hm
    apply mul_eq_zero_of_left
    have hlocal (x : RGAnchoredPositionTuple 1) :
        (JetKernel.localize D.p (infraredScale D.shell j) ⟨fun _ => 0, fun _ _ => 0, 0⟩).value
          2 (fun i => (jetQuadraticLabels ω i, m i)) x.val = 0 := by
      simp [JetKernel.localize, JetKernel.finSum, JetKernel.add, jetLocalQuadratic,
        jetLocalQuartic, JetKernel.onsite]
    trans ∑' _ : RGAnchoredPositionTuple 1, (0 : ℂ)
    · apply tsum_congr
      intro x
      apply mul_eq_zero_of_left
      simp only [KernelChart.kin, KernelChart.embed, hD, JetKernel.add, JetKernel.finSum,
        JetKernel.smul, Nat.reduceAdd, chartSineSlope_ordered, hm, and_false, ite_false, mul_zero,
        Finset.sum_const_zero, hlocal, add_zero]
    · simp
  · simp

/-- The common centered insertion and the native folded subtraction
have the same conserving first derivatives in both directions. -/
theorem chartCenteredKinetic_hasDerivAt (D : InfraredShellData) (j : ℕ)
    (ω a : Fin 2) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((chartCellCandidate D).kin j z).symbol
      1 (jetQuadraticLabels ω) (fun _ => t • jetMomentumBasis a))
      (z * chartCellUnit ω a) 0 := by
  have h (t : ℝ) :
      ((chartCellCandidate D).kin j z).symbol
        1 (jetQuadraticLabels ω) (fun _ => t • jetMomentumBasis a) =
        (z * chartCellUnit ω a) * (Real.sin t : ℂ) := by
    rw [chartCenteredKinetic_symbol_of_sine _ rfl]
    fin_cases a <;> simp [chartCellCandidate, jetMomentumBasis, Prod.smul_def, smul_eq_mul]
  simp_rw [h]
  simpa using ((Real.hasDerivAt_sin (0 : ℝ)).ofReal_comp).const_mul (z * chartCellUnit ω a)

private theorem chartNativeUnit_norm (ω a : Fin 2) : ‖chartNativeUnit ω a‖ = 1 := by
  fin_cases ω <;> fin_cases a <;> norm_num [chartNativeUnit]

private theorem chartCellUnit_norm_le (ω a : Fin 2) : ‖chartCellUnit ω a‖ ≤ 1 := by
  have h (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖(u + v) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_add_le u v]
  fin_cases a
  · simpa [chartCellUnit] using
      h _ _ (chartNativeUnit_norm ω 0) (chartNativeUnit_norm ω 1)
  · simpa [chartCellUnit] using
      h _ (-chartNativeUnit ω 1) (chartNativeUnit_norm ω 0) (by simp [chartNativeUnit_norm])

private theorem chartSine_approx (x r : ℝ) (hx : |x| ≤ r) (hr : r ≤ 1) :
    ‖(Real.sin x : ℂ) - (x : ℂ)‖ ≤ r ^ 2 / 6 := by
  have h := Real.abs_sub_sin_le x
  rw [abs_sub_comm] at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine h.trans ?_
  have hx₁ : |x| ≤ 1 := hx.trans hr
  have hxx : |x| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hxxx : |x| ^ 3 ≤ |x| ^ 2 := by
    simpa only [pow_succ _ 2, mul_one] using
      mul_le_mul_of_nonneg_left hx₁ (sq_nonneg |x|)
  linarith

/-- With the cell unit matched, the difference of the native and common
kinetic insertions gains two powers of conserving slow momentum. -/
theorem chartFoldedKinetic_sub_centered_le (D : InfraredShellData) (j : ℕ)
    (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) (hq : |q.1| + |q.2| ≤ 1) :
    ‖(chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
      ((chartCellCandidate D).kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤
      3 * ‖z‖ * (|q.1| + |q.2|) ^ 2 := by
  let r : ℝ := |q.1| + |q.2|
  let p := chartCellMomentum q
  let E := Complex.exp ((p.1 : ℂ) * Complex.I)
  let A := fun t u : ℝ =>
    z * chartNativeUnit ω 0 * (t : ℂ) + z * chartNativeUnit ω 1 * (u : ℂ)
  let B := fun t u : ℝ =>
    z * chartCellUnit ω 0 * (t : ℂ) + z * chartCellUnit ω 1 * (u : ℂ)
  let S : ℂ := A (Real.sin p.1) (Real.sin p.2)
  let T : ℂ := B (Real.sin q.1) (Real.sin q.2)
  have hr₀ : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hp₁ : |p.1| ≤ r := by
    simp only [p, chartCellMomentum, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    change |q.1 + q.2| / 2 ≤ |q.1| + |q.2|
    linarith [abs_add_le q.1 q.2]
  have hp₂ : |p.2| ≤ r := by
    simp only [p, chartCellMomentum, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    change |q.1 - q.2| / 2 ≤ |q.1| + |q.2|
    have hsub : |q.1 - q.2| ≤ |q.1| + |q.2| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le q.1 (-q.2)
    linarith [abs_nonneg q.1, abs_nonneg q.2]
  have hq₁ : |q.1| ≤ r := le_add_of_nonneg_right (abs_nonneg _)
  have hq₂ : |q.2| ≤ r := le_add_of_nonneg_left (abs_nonneg _)
  have hE : ‖E - 1‖ ≤ r := by
    dsimp only [E]
    rw [mul_comm (p.1 : ℂ) Complex.I]
    have he : ‖Complex.exp (Complex.I * (p.1 : ℂ)) - 1‖ ≤ ‖p.1‖ :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    rw [Real.norm_eq_abs] at he
    exact he.trans hp₁
  have hS : ‖S‖ ≤ 2 * ‖z‖ * r := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, chartNativeUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hp₁) (norm_nonneg z),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hp₂) (norm_nonneg z)]
  have hL : A p.1 p.2 = B q.1 q.2 := by
    unfold A B p
    simp [chartCellMomentum, chartCellUnit]
    push_cast
    ring
  have linearError (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
      (t u : ℝ) (ht : |t| ≤ r) (hu : |u| ≤ r) :
      ‖(z * c₁ * (Real.sin t : ℂ) + z * c₂ * (Real.sin u : ℂ)) -
        (z * c₁ * (t : ℂ) + z * c₂ * (u : ℂ))‖ ≤ ‖z‖ * (r ^ 2 / 3) := by
    rw [show (z * c₁ * (Real.sin t : ℂ) + z * c₂ * (Real.sin u : ℂ)) -
        (z * c₁ * (t : ℂ) + z * c₂ * (u : ℂ)) =
          z * c₁ * ((Real.sin t : ℂ) - (t : ℂ)) +
          z * c₂ * ((Real.sin u : ℂ) - (u : ℂ)) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have hterm (c : ℂ) (hc : ‖c‖ ≤ 1) (x : ℝ) (hx : |x| ≤ r) :
        ‖z‖ * ‖c‖ * ‖(Real.sin x : ℂ) - (x : ℂ)‖ ≤ ‖z‖ * (r ^ 2 / 6) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul hc (chartSine_approx x r hx hq)
        (norm_nonneg _) zero_le_one
    linarith [hterm c₁ hc₁ t ht, hterm c₂ hc₂ u hu]
  have hA : ‖S - A p.1 p.2‖ ≤ ‖z‖ * (r ^ 2 / 3) :=
    linearError _ _ (chartNativeUnit_norm _ _).le (chartNativeUnit_norm _ _).le _ _ hp₁ hp₂
  have hB : ‖T - B q.1 q.2‖ ≤ ‖z‖ * (r ^ 2 / 3) :=
    linearError _ _ (chartCellUnit_norm_le _ _) (chartCellUnit_norm_le _ _) _ _ hq₁ hq₂
  rw [chartFoldedKinetic_symbol, chartCellKineticSymbol_factor,
    chartCenteredKinetic_symbol_of_sine _ rfl]
  have hf : chartNativeUnit ω 0 * z * (Real.sin p.1 : ℂ) +
      chartNativeUnit ω 1 * z * (Real.sin p.2 : ℂ) = S := by
    simp only [S, A, mul_comm z]
  change ‖E * _ - T‖ ≤ 3 * ‖z‖ * r ^ 2
  rw [hf, show E * S - T = ((E - 1) * S + (S - A p.1 p.2)) - (T - B q.1 q.2) by rw [hL]; ring]
  refine (norm_sub_le _ _).trans ?_
  have hprod := mul_le_mul hE hS (norm_nonneg _) hr₀
  rw [← norm_mul] at hprod
  have htotal := (norm_add_le ((E - 1) * S) (S - A p.1 p.2)).trans (add_le_add hprod hA)
  linarith [mul_nonneg (norm_nonneg z) (sq_nonneg r)]

/-- With the incoming field ratio in the half-disc, the kinetic
defect retains its quadratic momentum gain after field normalization. -/
theorem chartFoldedKinetic_normalized_sub_centered_le (D : InfraredShellData) (j : ℕ)
    (ω : Fin 2) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) (q : ℝ × ℝ) (hq : |q.1| + |q.2| ≤ 1) :
    ‖((chartFoldedKinetic z).normalize (1 + z)).symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
      (((chartCellCandidate D).kin j z).normalize (1 + z)).symbol
        1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤
      6 * ‖z‖ * (|q.1| + |q.2|) ^ 2 := by
  rw [JetKernel.symbol_normalize, JetKernel.symbol_normalize]
  norm_num only [Nat.reduceAdd, Nat.reduceDiv, pow_one]
  rw [← mul_sub, norm_mul, norm_inv]
  have hnorm : 1 / 2 ≤ ‖1 + z‖ := by
    have hh := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one] at hh
    linarith
  have hinv : ‖1 + z‖⁻¹ ≤ 2 := by
    exact (inv_anti₀ (by norm_num) hnorm).trans_eq (by norm_num)
  calc
    _ ≤ 2 * (3 * ‖z‖ * (|q.1| + |q.2|) ^ 2) :=
      mul_le_mul hinv (chartFoldedKinetic_sub_centered_le D j ω z q hq) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A global version of the quadratic bound, valid also on the
outer part of the first folded inner shell. -/
theorem chartFoldedKinetic_sub_centered_global_le (D : InfraredShellData) (j : ℕ)
    (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) :
    ‖(chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
      ((chartCellCandidate D).kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤
      4 * ‖z‖ * (|q.1| + |q.2|) ^ 2 := by
  let r := |q.1| + |q.2|
  by_cases hq : r ≤ 1
  · exact (chartFoldedKinetic_sub_centered_le D j ω z q hq).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)) (sq_nonneg r))
  have hr : 1 ≤ r := le_of_lt (lt_of_not_ge hq)
  have hs (x : ℝ) : ‖(Real.sin x : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one x
  have hb (c : ℂ) (hc : ‖c‖ ≤ 1) (u : ℝ) : ‖z * c * (Real.sin u : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [one_mul] using mul_le_mul hc (hs u) (norm_nonneg _) zero_le_one)
  have hnative :
      ‖(chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤ 2 * ‖z‖ := by
    rw [chartFoldedKinetic_symbol, chartCellKineticSymbol_factor,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [mul_comm (chartNativeUnit ω _) z]
    exact (norm_add_le _ _).trans
      ((add_le_add (hb _ (chartNativeUnit_norm ω 0).le _) (hb _ (chartNativeUnit_norm ω 1).le _)).trans_eq (by ring))
  have hcentered :
      ‖((chartCellCandidate D).kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤ 2 * ‖z‖ := by
    rw [chartCenteredKinetic_symbol_of_sine _ rfl]
    change ‖z * chartCellUnit ω 0 * (Real.sin q.1 : ℂ) +
      z * chartCellUnit ω 1 * (Real.sin q.2 : ℂ)‖ ≤ _
    exact (norm_add_le _ _).trans
      ((add_le_add (hb _ (chartCellUnit_norm_le ω 0) _) (hb _ (chartCellUnit_norm_le ω 1) _)).trans_eq (by ring))
  refine (norm_sub_le _ _).trans ((add_le_add hnative hcentered).trans ?_)
  have hr₂ : (1 : ℝ) ≤ r ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hr 2
  nlinarith [mul_le_mul_of_nonneg_left hr₂ (norm_nonneg z)]

end TiltedIsing.Impl.Reference.GMT17Native
