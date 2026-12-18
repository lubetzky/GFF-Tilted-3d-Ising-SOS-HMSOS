-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumArity
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import all TiltedIsing.Impl.Reference.C3WardVacuumArity
import TiltedIsing.Impl.Reference.C3WardVacuumDilation
import TiltedIsing.Impl.Reference.C3WardVacuumParity
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Summing the branching scalar arities -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem wardVacuumHistoryWeight_smul
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin m → V) (C : Matrix (Fin m) (Fin m) ℂ)
    (H : ContractionHistory m S.toList.length) (a : ℂ) :
    let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    (∫ t in I, (wickResidualMatrix S b w (a • C) t H).det) *
        contractionCovarianceProduct (a • C) H =
      a^m * ((∫ t in I, (wickResidualMatrix S b w C t H).det) *
        contractionCovarianceProduct C H) := by
  intro I
  have hMatrix t : wickResidualMatrix S b w (a • C) t H =
      a • wickResidualMatrix S b w C t H := by
    ext i k
    simp only [wickResidualMatrix, Matrix.smul_apply, smul_eq_mul]
    ring
  have hSelected : contractionCovarianceProduct (a • C) H =
      a^S.toList.length * contractionCovarianceProduct C H := by
    simp only [jetKernelOneStep_history_covariance_prod, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hMatrix, Matrix.det_smul, Fintype.card_fin, hSelected]
  rw [MeasureTheory.integral_const_mul]
  rw [show (a^m : ℂ) = a^(m-S.toList.length)*a^S.toList.length by
    rw [← pow_add, Nat.sub_add_cancel (contractionHistory_le H)]]
  ring

/-- The scalar history in the transported UV Fourier probes equals the
radius-two history in the same restored measures. Reversing the slot
order uses oddness of the antiperiodic line. Each fast pair contributes
`-sqrt Δ` in the orientation of the radius-two history. -/
theorem packet7C3WardVacuumHistoryIntegral_eq_of_retainedProbes
    {n m : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (S : Finset (ForestPair (Fin n))) (b w : Fin m → Σ i, Fin (f i))
    (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let C (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i k => ∑ l,
        packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
          (TwoBlock.phiIdx l false) *
        packet7C3WardShellVacuumCovariance P c L j z l *
        packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
          (TwoBlock.phiIdx l true)
    (∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
      contractionCovarianceProduct (C x) H.val
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))]) =
      (-(P.sqrtDisc : ℂ))^m * packet7C3WardVacuumHistoryIntegral P 2 T j z S b w χ ψ H K := by
  intro c T a C
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let D (x : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
    if χ i = ψ k then
      -packet7C3WardVacuumPosition P 2 T j z (if χ i then 1 else -1)
        (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
    else 0
  let α : ℂ := -(P.sqrtDisc : ℂ)
  have hMatrix (x : X) : C x = α • D x := by
    ext i k
    have he := packet7C3WardRetainedVacuumProbe_contract P s L hs hL j z (χ i) (ψ k)
      (x (b i).1 (.inl (b i).2)) (x (w k).1 (.inl (w k).2))
    dsimp only at he
    simp only [C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [he]
    by_cases h : χ i = ψ k
    · simp only [if_pos h, D, Matrix.of_apply]
      rw [← neg_sub (x (b i).1 (.inl (b i).2)),
        packet7C3WardVacuumPosition_neg P 2 T (by norm_num) (mul_pos hs hL)]
    · simp only [D, Matrix.of_apply, if_neg h, mul_zero]
  unfold packet7C3WardVacuumHistoryIntegral
  change _ = α^m * (∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (D x) t H.val).det) *
    contractionCovarianceProduct (D x) H.val
    ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))])
  have hα : α^m = ((-P.sqrtDisc)^m : ℝ) := by simp only [α, Complex.ofReal_pow, Complex.ofReal_neg]
  simp_rw [hMatrix, wardVacuumHistoryWeight_smul, hα, ← Complex.real_smul]
  rw [VectorMeasure.integral_fun_smul]

/-- For branching scalar histories, the factor `n!` at arity `n + 2`
is paid by the activity coefficient `1/(n+2)!`. The occupied vertices
then sum against their joint incoming mass. This is the numerical
summation of the bound in `packet7C3WardVacuumHistory_sum_le`. -/
theorem packet7C3WardVacuum_branchingAritySum_le
    {X : Type*} (mass : X → ℝ≥0∞) (area μ : ℝ≥0∞)
    (row : (n : ℕ) → (Fin (n + 2) → X) → ℝ≥0∞)
    (hrow : ∀ n x, row n x ≤
      area * (∏ i, mass (x i)) *
        (((n.factorial : ℝ≥0∞) / 2^(n+2)) * μ^(n+1))) :
    (∑' n, ∑' x, row n x / ((n+2).factorial : ℝ≥0∞)) ≤
      area * (∑' x, mass x)^2 * μ * (1 - (∑' x, mass x) * μ)⁻¹ := by
  let A := ∑' x, mass x
  have hstep (n : ℕ) :
      (∑' x, row n x / ((n+2).factorial : ℝ≥0∞)) ≤
        (area * A^2 * μ) * (A*μ)^n := by
    have hFac : (n.factorial : ℝ≥0∞) / 2^(n+2) ≤ ((n+2).factorial : ℝ≥0∞) := by
      calc
        _ ≤ (n.factorial : ℝ≥0∞) := by
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (one_le_pow_of_one_le' (by norm_num) _))
        _ ≤ _ := by exact_mod_cast Nat.factorial_le (by omega : n ≤ n+2)
    have hFacNe : (((n+2).factorial : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hFacPos : (((n+2).factorial : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n+2)).ne'
    calc
      _ ≤ ∑' x : Fin (n+2) → X, (area * μ^(n+1)) * ∏ i, mass (x i) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        apply (ENNReal.div_le_iff_le_mul (Or.inl hFacPos) (Or.inl hFacNe)).mpr
        refine (hrow n x).trans ((mul_le_mul' le_rfl (mul_le_mul' hFac le_rfl)).trans_eq ?_)
        ac_rfl
      _ = (area * μ^(n+1)) * A^(n+2) := by
        rw [ENNReal.tsum_mul_left, tsum_pi_product]
        simp only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by rw [pow_add A, pow_succ μ, mul_pow]; ac_rfl
  calc
    _ ≤ ∑' n, (area * A^2 * μ) * (A*μ)^n := ENNReal.tsum_le_tsum hstep
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

 /-- At one branching order, the activity factorial pays for the tree
factorial and the occupied vertices sum against their joint incoming mass.
This is the `hstep n` estimate used in the geometric-series argument. -/
theorem packet7C3WardVacuum_branchingArity_le
    {X : Type*} (mass : X → ℝ≥0∞) (area μ : ℝ≥0∞)
    (row : (n : ℕ) → (Fin (n + 2) → X) → ℝ≥0∞)
    (hrow : ∀ n x, row n x ≤
      area * (∏ i, mass (x i)) *
        (((n.factorial : ℝ≥0∞) / 2^(n+2)) * μ^(n+1))) :
    ∀ n, (∑' x, row n x / ((n+2).factorial : ℝ≥0∞)) ≤
      (area * (∑' x, mass x)^2 * μ) * ((∑' x, mass x)*μ)^n := by
  let A := ∑' x, mass x
  intro n
  have hFac : (n.factorial : ℝ≥0∞) / 2^(n+2) ≤ ((n+2).factorial : ℝ≥0∞) := by
    calc
      _ ≤ (n.factorial : ℝ≥0∞) := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (one_le_pow_of_one_le' (by norm_num) _))
      _ ≤ _ := by exact_mod_cast Nat.factorial_le (by omega : n ≤ n+2)
  have hFacNe : (((n+2).factorial : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hFacPos : (((n+2).factorial : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n+2)).ne'
  calc
    _ ≤ ∑' x : Fin (n+2) → X, (area * μ^(n+1)) * ∏ i, mass (x i) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      apply (ENNReal.div_le_iff_le_mul (Or.inl hFacPos) (Or.inl hFacNe)).mpr
      refine (hrow n x).trans ((mul_le_mul' le_rfl (mul_le_mul' hFac le_rfl)).trans_eq ?_)
      ac_rfl
    _ = (area * μ^(n+1)) * A^(n+2) := by
      rw [ENNReal.tsum_mul_left, tsum_pi_product]
      simp only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [pow_add A, pow_succ μ, mul_pow]; ac_rfl

end TiltedIsing.Impl.Reference
