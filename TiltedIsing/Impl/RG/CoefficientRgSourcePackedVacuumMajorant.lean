-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import Mathlib.Tactic

/-! # Evaluation of a packed scalar Taylor majorant -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private theorem vacuumTaylorMajorant_packedSum_le
    {I : Type*} (mass : ℕ → I → ℝ)
    {R x b : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hPacked : x * R < 1)
    (hmass : ∀ n u, 0 ≤ mass n u)
    (hs : ∀ n, (Summable fun u => mass n u) ∧ (∑' u, mass n u) ≤ b * x ^ n) :
    let cost (z : ℕ × I) := mass z.1 z.2 * R ^ z.1
    Summable cost ∧ (∑' z, cost z) ≤ b / (1 - x * R) := by
  intro cost
  have hcost (n : ℕ) : Summable (fun u => cost (n, u)) ∧
      (∑' u, cost (n, u)) ≤ b * (x * R) ^ n := by
    refine ⟨(hs n).1.mul_right (R ^ n), ?_⟩
    change (∑' u, mass n u * R ^ n) ≤ _
    rw [tsum_mul_right]
    simpa only [mul_pow, ← mul_assoc] using
      mul_le_mul_of_nonneg_right (hs n).2 (pow_nonneg hR _)
  have hgeom : Summable (fun n : ℕ => b * (x * R) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hx hR) hPacked).mul_left b
  have hnon (z : ℕ × I) : 0 ≤ cost z := mul_nonneg (hmass z.1 z.2) (pow_nonneg hR _)
  have hcostMajor := hgeom.of_nonneg_of_le (fun n => tsum_nonneg fun u => hnon (n, u))
    (fun n => (hcost n).2)
  have hcost' : Summable cost :=
    (summable_prod_of_nonneg hnon).mpr ⟨fun n => (hcost n).1, hcostMajor⟩
  have hcostSum : (∑' z, cost z) ≤ b / (1 - x * R) := by
    rw [hcost'.tsum_prod]
    refine (hcostMajor.tsum_le_tsum (fun n => (hcost n).2) hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hx hR) hPacked, div_eq_mul_inv]
  exact ⟨hcost', hcostSum⟩

/-- Evaluate an absolute fixed-tuple majorant at a source amplitude
inside the packed Taylor disc. The geometric loss uses the actual
ratio on this support (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem vacuumRows_norm_le_of_packedBasisMajorant
    {I : Type*} {E : Finset CoefficientRgEdge}
    (f : I → CoefficientRgFiniteSource E → ℂ)
    {L R b : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hPacked : L * (E.card : ℝ) * R < 1)
    (hAnalytic : ∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 R))
    (hCoeff : ∀ (n : ℕ) (e : Fin n → E),
      let row u := ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ b * L ^ n)
    (a : CoefficientRgFiniteSource E) (ha : ‖a‖ < R) :
    (Summable fun u => ‖f u a‖) ∧ (∑' u, ‖f u a‖) ≤ b / (1 - L * (E.card : ℝ) * R) := by
  classical
  let p (u : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0
  let x := L * (E.card : ℝ)
  have hx : 0 ≤ x := mul_nonneg hL (Nat.cast_nonneg _)
  have hs (n : ℕ) : (Summable fun u => ‖p u n‖) ∧ (∑' u, ‖p u n‖) ≤ b * x ^ n := by
    let major (u : I) := ∑ e : Fin n → E, ‖coefficientRgSourceTaylorReadout (f u) e‖
    have hsum : Summable major := summable_sum fun e _ => (hCoeff n e).1
    have hdom (u : I) : ‖p u n‖ ≤ major u := coefficientRgSourceTaylor_operatorNorm_le (f u) n
    have hp := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
    refine ⟨hp, (hp.tsum_le_tsum hdom hsum).trans ?_⟩
    dsimp only [major]
    rw [Summable.tsum_finsetSum (fun e _ => (hCoeff n e).1)]
    refine (Finset.sum_le_sum fun e _ => (hCoeff n e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, x, mul_pow]
    ring
  let cost (z : ℕ × I) := ‖p z.2 z.1‖ * R ^ z.1
  obtain ⟨hc, hcSum⟩ : Summable cost ∧ (∑' z, cost z) ≤ b / (1 - x * R) :=
    vacuumTaylorMajorant_packedSum_le (fun n u => ‖p u n‖) hR.le hx hPacked
      (fun _ _ => norm_nonneg _) hs
  let q (z : ℕ × I) := p z.2 z.1 (fun _ => a)
  have hdom (z : ℕ × I) : ‖q z‖ ≤ cost z := by
    refine ((p z.2 z.1).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cost]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha.le _) (norm_nonneg _)
  have hq : Summable fun z => ‖q z‖ :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hball : a ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (ENNReal.ofReal R) := by
    rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  have hterm (u : I) : HasSum (fun n => q (n, u)) (f u a) := by
    let e (n : ℕ) := (n, u)
    have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
    have hu := hc.comp_injective he
    have hp := coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant
      (f u) hR (hAnalytic u) hu
    simpa only [zero_add] using hp.hasSum hball
  have hnorm (u : I) : ‖f u a‖ ≤ ∑' n, ‖q (n, u)‖ := by
    rw [← (hterm u).tsum_eq]
    exact norm_tsum_le_tsum_norm (hq.comp_injective (fun _ _ h => congrArg Prod.fst h))
  have hq' : Summable (fun z : I × ℕ => ‖q (z.2, z.1)‖) := hq.prod_symm
  have hqParts := (summable_prod_of_nonneg (fun z : I × ℕ => norm_nonneg (q (z.2, z.1)))).mp hq'
  have hAt : Summable fun u => ‖f u a‖ :=
    hqParts.2.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  refine ⟨hAt, ?_⟩
  calc
    _ ≤ ∑' u, ∑' n, ‖q (n, u)‖ := hAt.tsum_le_tsum hnorm hqParts.2
    _ = ∑' z : I × ℕ, ‖q (z.2, z.1)‖ := hq'.tsum_prod.symm
    _ = ∑' z, ‖q z‖ := (Equiv.prodComm I ℕ).tsum_eq (fun z => ‖q z‖)
    _ ≤ _ := (hq.tsum_le_tsum hdom hc).trans hcSum

end TiltedIsing.Impl.RG

end
