-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Tactic

/-! # Normal summation of signed projected rows from source-order bounds -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Transfer
open scoped Topology ENNReal

private theorem geometricCoefficientMass {I : Type*} (a : ℕ → I → ℝ)
    {B R d : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hd : 0 ≤ d) (hPack : d * R ≤ 1/2)
    (hn : ∀ n i, 0 ≤ a n i)
    (ha : ∀ n, Summable (a n) ∧ (∑' i, a n i) ≤ B * d^n) :
    let mass (z : I × ℕ) := a z.2 z.1 * R^z.2
    Summable mass ∧ (∑' z, mass z) ≤ 2 * B := by
  intro mass
  let b (z : ℕ × I) := a z.1 z.2 * R ^ z.1
  let env (n : ℕ) := B * (1 / 2 : ℝ)^n
  have hr₀ : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hr₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have henv : Summable env := (summable_geometric_of_lt_one hr₀ hr₁).mul_left B
  have hBounds (n : ℕ) : (∑' i, b (n,i)) ≤ env n := by
    change (∑' i, a n i * R^n) ≤ B * (1/2)^n
    rw [tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hR n)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd hR) hPack n) hB
  have hb₀ (z : ℕ × I) : 0 ≤ b z := mul_nonneg (hn z.1 z.2) (pow_nonneg hR _)
  have houter : Summable (fun n => ∑' i, b (n,i)) :=
    henv.of_nonneg_of_le (fun n => tsum_nonneg fun i => hb₀ (n,i)) hBounds
  have hb : Summable b :=
    (summable_prod_of_nonneg hb₀).mpr ⟨fun n => (ha n).1.mul_right (R^n), houter⟩
  refine ⟨hb.prod_symm, ?_⟩
  have hsum : (∑' n, env n) = 2 * B := by
    dsimp only [env]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    norm_num [mul_comm]
  calc
    (∑' z, mass z) = ∑' z, b z := (Equiv.prodComm I ℕ).tsum_eq b
    _ = ∑' n, ∑' i, b (n,i) := hb.tsum_prod
    _ ≤ ∑' n, env n := houter.tsum_le_tsum hBounds henv
    _ = 2 * B := hsum

private theorem sourceWindingTaylorMass_of_basisEnvelope
    {I : Type*} {E : Finset CoefficientRgEdge} (row : I → CoefficientRgFiniteSource E → ℂ)
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hPacking : L * (E.card : ℝ) * R ≤ 1 / 2)
    (hCoeff : ∀ n (e : Fin n → E), Summable (fun i => ‖coefficientRgSourceTaylorReadout (row i) e‖) ∧
      (∑' i, ‖coefficientRgSourceTaylorReadout (row i) e‖) ≤ B * L^n) :
    let p (i : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
      fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (row i) 0
    let mass (z : I × ℕ) := ‖p z.1 z.2‖ * R ^ z.2
    Summable mass ∧ (∑' z, mass z) ≤ 2 * B := by
  intro p mass
  let d := L * (E.card : ℝ)
  have hd : 0 ≤ d := mul_nonneg hL (Nat.cast_nonneg _)
  have hsOp (n : ℕ) : Summable (fun i => ‖p i n‖) ∧ (∑' i, ‖p i n‖) ≤ B * d^n := by
    let major (i : I) := ∑ e : Fin n → E, ‖coefficientRgSourceTaylorReadout (row i) e‖
    have hsum : Summable major := summable_sum fun e _ => (hCoeff n e).1
    have hdom (i : I) : ‖p i n‖ ≤ major i := coefficientRgSourceTaylor_operatorNorm_le (row i) n
    have hp := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
    refine ⟨hp, (hp.tsum_le_tsum hdom hsum).trans ?_⟩
    dsimp only [major]
    rw [Summable.tsum_finsetSum (fun e _ => (hCoeff n e).1)]
    refine (Finset.sum_le_sum fun e _ => (hCoeff n e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, d, mul_pow]
    ring
  exact geometricCoefficientMass (fun n i => ‖p i n‖) hB hR hd hPacking
    (fun _ _ => norm_nonneg _) hsOp

private theorem sourceWindingMass_le_of_taylormass
    {I : Type*} {E : Finset CoefficientRgEdge}
    (row : I → CoefficientRgFiniteSource E → ℂ)
    (p : I → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ) {R : ℝ}
    (hp : ∀ u, HasFPowerSeriesOnBall (row u) (p u) 0 (ENNReal.ofReal R))
    (hm : Summable (fun z : I × ℕ => ‖p z.1 z.2‖ * R^z.2))
    (X : CoefficientRgFiniteSource E) (hX : X ∈ Metric.ball 0 R) :
    Summable (fun i => ‖row i X‖) ∧
      (∑' i, ‖row i X‖) ≤ ∑' z : I × ℕ, ‖p z.1 z.2‖ * R^z.2 := by
  let mass (z : I × ℕ) := ‖p z.1 z.2‖ * R ^ z.2
  have hR' : ‖X‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hX
  have hX' : X ∈ Metric.eball 0 (ENNReal.ofReal R) := by
    simpa only [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hR'
  have hf (i : I) : ‖row i X‖ ≤ ∑' n, mass (i,n) := by
    let term (n : ℕ) := p i n (fun _ => X)
    have ht (n : ℕ) : ‖term n‖ ≤ mass (i,n) := by
      refine ((p i n).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mass]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR'.le _) (norm_nonneg _)
    have hA := (hp i).hasSum hX'
    simp only [zero_add] at hA
    have hS := (hm.prod_factor i).of_nonneg_of_le (fun _ => norm_nonneg _) ht
    rw [← hA.tsum_eq]
    exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum ht (hm.prod_factor i))
  have hs := hm.prod.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  exact ⟨hs, (hs.tsum_le_tsum hf hm.prod).trans_eq hm.tsum_prod.symm⟩

/-- An all-source-order majorant gives absolute summation on a common
smaller source disc, with the same signed coordinates before and after
differentiation. The prefactor in the order bounds survives summation
on the disc. The signed germ identification is an independent input.
In particular the repeated-source mass uses the supplied order-two
bound without a loss of spatial decay. -/
theorem sourceWindingReadout_of_basisEnvelope
    {I : Type*} {E : Finset CoefficientRgEdge}
    (row : I → CoefficientRgFiniteSource E → ℂ)
    (total : CoefficientRgFiniteSource E → ℂ)
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hPacking : L * (E.card : ℝ) * R ≤ 1 / 2)
    (hAnalytic : ∀ i, AnalyticOnNhd ℂ (row i) (Metric.ball 0 R))
    (hCoeff : ∀ n (e : Fin n → E), Summable (fun i => ‖coefficientRgSourceTaylorReadout (row i) e‖) ∧
      (∑' i, ‖coefficientRgSourceTaylorReadout (row i) e‖) ≤ B * L^n)
    (hEq : (fun X => ∑' i, row i X) =ᶠ[𝓝 0] total) :
    (∀ X ∈ Metric.ball 0 R, Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ 2 * B) ∧
    ∀ n (e : Fin n → E),
      HasSum (fun i => coefficientRgSourceTaylorReadout (row i) e)
        (coefficientRgSourceTaylorReadout total e) ∧
      coefficientRgSourceTaylorReadout (fun X => ∑' i, row i X) e =
        coefficientRgSourceTaylorReadout total e := by
  let f (X : CoefficientRgFiniteSource E) := ∑' i, row i X
  let p (i : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (row i) 0
  obtain ⟨hMass, hpmass⟩ := sourceWindingTaylorMass_of_basisEnvelope row hB hL hR.le hPacking hCoeff
  have hp (u : I) : HasFPowerSeriesOnBall (row u) (p u) 0 (ENNReal.ofReal R) :=
    coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant (row u) hR
      (hAnalytic u) (hMass.prod_factor u)
  obtain ⟨hOp, _, hP⟩ := hmsosSampledShell_tsum_hasPowerSeriesOnBall row hR p hp hMass
  constructor
  · intro X hX
    have h := sourceWindingMass_le_of_taylormass row p hp hMass X hX
    exact ⟨h.1, h.2.trans hpmass⟩
  · intro n e
    have hs := coefficientRgSourceTaylorReadout_sum_rows row f
      (fun i => (hp i).analyticAt) hOp hP e
    have he : coefficientRgSourceTaylorReadout f e = coefficientRgSourceTaylorReadout total e := by
      unfold coefficientRgSourceTaylorReadout
      rw [(hEq.iteratedFDeriv ℂ n).eq_of_nhds]
    exact ⟨(he.symm.trans hs) ▸ (hCoeff n e).1.of_norm.hasSum, he⟩

end TiltedIsing.Impl.RG.Packet3

