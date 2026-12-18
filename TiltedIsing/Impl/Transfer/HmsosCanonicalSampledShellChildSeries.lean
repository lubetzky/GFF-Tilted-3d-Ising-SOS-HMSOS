-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteRows
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceRows
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import Mathlib.Tactic

/-! # Normal convergence from fixed-tuple child masses -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Metric
open scoped ENNReal NNReal

private theorem sampledChild_multilinear_norm_le
    {E : Finset CoefficientRgEdge} (m : ℕ) (c : (Fin m → E) → ℂ) :
    ‖coefficientRgSourceTaylorMultilinear m c‖ ≤ ∑ e, ‖c e‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  rw [coefficientRgSourceTaylorMultilinear_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => norm_le_pi_norm (v i) (e i))) (norm_nonneg _)

/-- A fixed-tuple bound over the complete spatial row yields joint normal
convergence, including the degree-zero row if present. The only source
count is the number of ordered tuples, paid by shrinking the radius
for this support. The joint mass has a geometric bound at that radius
(the proof of Theorem 5.34 [`thm:bulk-source-functional`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_childSeries_of_fixedTupleMass
    {X : Type*} {E : Finset CoefficientRgEdge}
    (K : CoefficientRgFiniteSource E → X → ℂ) (W : X → ℝ) (hW : ∀ x, 1 ≤ W x)
    {C B R : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R)
    (hRate : ((E.card : ℝ) * C) * R ≤ 1 / 2)
    (hrows : ∀ x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => K A x) p 0 (ENNReal.ofReal R))
    (hMass : ∀ m (e : Fin m → E),
      let a x := W x * ‖coefficientRgSourceTaylorReadout (fun A => K A x) e‖
      Summable a ∧ ∑' x, a x ≤ B * C ^ m) :
    let p (x : X) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ := fun m =>
      coefficientRgSourceTaylorMultilinear m
        (fun e => coefficientRgSourceTaylorReadout (fun A => K A x) e)
    (∀ x, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => K A x) (p x) 0 (ENNReal.ofReal R)) ∧
      (Summable fun xm : X × ℕ => W xm.1 * ‖p xm.1 xm.2‖ * R ^ xm.2) ∧
      (∑' xm : X × ℕ, W xm.1 * ‖p xm.1 xm.2‖ * R ^ xm.2) ≤ 2 * B := by
  classical
  intro p
  let a (m : ℕ) (e : Fin m → E) (x : X) :=
    W x * ‖coefficientRgSourceTaylorReadout (fun A => K A x) e‖
  let f (m : ℕ) (x : X) := W x * ‖p x m‖
  have ha (m : ℕ) (x : X) : f m x ≤ ∑ e, a m e x := by
    dsimp only [f, p, a]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sampledChild_multilinear_norm_le _ _) (zero_le_one.trans (hW x))
  have hf (m : ℕ) : Summable (f m) ∧ ∑' x, f m x ≤ B * ((E.card : ℝ) * C) ^ m := by
    have hs : Summable (fun x => ∑ e, a m e x) :=
      summable_sum (s := Finset.univ) fun e _ => (hMass m e).1
    have h : Summable (f m) := hs.of_nonneg_of_le
      (fun x => mul_nonneg (zero_le_one.trans (hW x)) (norm_nonneg _)) (ha m)
    refine ⟨h, (h.tsum_le_tsum (ha m) hs).trans ?_⟩
    rw [Summable.tsum_finsetSum (fun e _ => (hMass m e).1)]
    calc
      _ ≤ ∑ _e : Fin m → E, B * C ^ m := Finset.sum_le_sum fun e _ => (hMass m e).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, mul_pow]
        push_cast
        ring
  let q (m : ℕ) (x : X) := f m x * R ^ m
  have hq₀ (m : ℕ) (x : X) : 0 ≤ q m x :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (hW x)) (norm_nonneg _)) (pow_nonneg hR.le _)
  have hq (m : ℕ) : Summable (q m) := (hf m).1.mul_right _
  have hqMass (m : ℕ) : ∑' x, q m x ≤ B * (1 / 2 : ℝ) ^ m := by
    dsimp only [q]
    rw [tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right (hf m).2 (pow_nonneg hR.le _)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hR.le) hRate _) hB
  have hGeo := hasSum_geometric_two.mul_left B
  have hOuter : Summable (fun m => ∑' x, q m x) :=
    hGeo.summable.of_nonneg_of_le (fun m => tsum_nonneg (hq₀ m)) hqMass
  have hJoint : Summable (fun mx : ℕ × X => q mx.1 mx.2) :=
    (summable_prod_of_nonneg (fun mx : ℕ × X => hq₀ mx.1 mx.2)).mpr ⟨hq, hOuter⟩
  refine ⟨?_, hJoint.prod_symm, ?_⟩
  · intro x
    obtain ⟨p₀, hp₀⟩ := hrows x
    have hs : Summable (fun m => ‖p x m‖ * R ^ m) :=
      (hJoint.prod_symm.prod_factor x).of_nonneg_of_le (fun _ => by positivity) (fun m => by
        change ‖p x m‖ * R ^ m ≤ (W x * ‖p x m‖) * R ^ m
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (hW x))
    refine ⟨?_, ENNReal.ofReal_pos.mpr hR, ?_⟩
    · rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
      exact (p x).le_radius_of_summable hs
    · intro A hA
      simpa only [zero_add, p, coefficientRgSourceTaylorMultilinear_apply_const] using
        coefficientRgSourceTaylor_hasSum_of_powerSeries hp₀ hA
  · change (∑' xm : X × ℕ, q xm.2 xm.1) ≤ 2 * B
    rw [← (Equiv.prodComm ℕ X).tsum_eq (fun xm : X × ℕ => q xm.2 xm.1)]
    change (∑' mx : ℕ × X, q mx.1 mx.2) ≤ 2 * B
    rw [hJoint.tsum_prod]
    exact (hOuter.tsum_le_tsum hqMass hGeo.summable).trans_eq (by rw [hGeo.tsum_eq, mul_comm])

/-- Evaluating a normally convergent marked series inside its
support disc preserves the all-position and all-degree mass bound.
This yields the fixed-amplitude input for the mixed terminal readout
from the same signed coefficients used in the shell comparison
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_childMass_le_of_series
    {X : Type*} {E : Finset CoefficientRgEdge}
    (K : CoefficientRgFiniteSource E → X → ℂ) (W : X → ℝ) (hW : ∀ x, 1 ≤ W x)
    {R : ℝ} (hR : 0 < R)
    (p : X → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ)
    (hrows : ∀ x, HasFPowerSeriesOnBall (fun A => K A x) (p x) 0 (ENNReal.ofReal R))
    (hMass : Summable fun xm : X × ℕ => W xm.1 * ‖p xm.1 xm.2‖ * R ^ xm.2)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ < R) :
    Summable (fun x => W x * ‖K A x‖) ∧
      (∑' x, W x * ‖K A x‖) ≤ ∑' xm : X × ℕ, W xm.1 * ‖p xm.1 xm.2‖ * R ^ xm.2 := by
  let q (x : X) (m : ℕ) := W x * ‖p x m‖ * R ^ m
  have hq (x : X) (m : ℕ) : 0 ≤ q x m :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (hW x)) (norm_nonneg _)) (pow_nonneg hR.le m)
  have hOuter := ((summable_prod_of_nonneg (fun xm : X × ℕ => hq xm.1 xm.2)).mp hMass).2
  have hball : A ∈ Metric.eball 0 (ENNReal.ofReal R) := by
    rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  have hBound (x : X) : W x * ‖K A x‖ ≤ ∑' m, q x m := by
    let u (m : ℕ) := p x m (fun _ => A)
    have hu (m : ℕ) : ‖u m‖ ≤ ‖p x m‖ * R ^ m := by
      refine ((p x m).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA.le _) (norm_nonneg _)
    have hq' : Summable (fun m => ‖p x m‖ * R ^ m) := (hMass.prod_factor x).of_nonneg_of_le
      (fun _ => by positivity) (fun m => by
        dsimp only [q]
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (hW x))
    have hNorm : Summable (fun m => ‖u m‖) :=
      hq'.of_nonneg_of_le (fun _ => norm_nonneg _) hu
    have huv : HasSum u (K A x) := by simpa only [zero_add] using (hrows x).hasSum hball
    calc
      _ ≤ W x * (∑' m, ‖u m‖) :=
        mul_le_mul_of_nonneg_left (huv.tsum_eq ▸ norm_tsum_le_tsum_norm hNorm)
          (zero_le_one.trans (hW x))
      _ ≤ _ := by
        simp only [q, mul_assoc, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hNorm.tsum_le_tsum hu hq') (zero_le_one.trans (hW x))
  have hS := hOuter.of_nonneg_of_le
    (fun x => mul_nonneg (zero_le_one.trans (hW x)) (norm_nonneg _)) hBound
  exact ⟨hS, (hS.tsum_le_tsum hBound hOuter).trans_eq hMass.tsum_prod.symm⟩

end TiltedIsing.Impl.Transfer

end
