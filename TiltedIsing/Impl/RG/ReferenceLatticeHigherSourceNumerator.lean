-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTerminalMoments
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceCauchy
public import TiltedIsing.Impl.RG.ReferenceLatticeWardEvaluation
public import TiltedIsing.Impl.RG.ReferenceLatticeWardCarrierModulation
public import Mathlib.RingTheory.PowerSeries.Trunc
import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteXAnalysis
import Mathlib.Tactic

/-! # Clearing the vacuum denominator in a connected source coefficient -/

public section

open Classical Filter Metric PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators Topology Polynomial

namespace TiltedIsing.Impl.RG

/-- The polynomial in the carrier coupling for a fixed unnormalized insertion.
The mark can be any product of the prescribed finite density sources. -/
@[expose] noncomputable def referenceLatticeCarrierInsertionPolynomial
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ[X] :=
  trunc (referenceLatticeCarrierWardExpDegree D) (PowerSeries.mk fun r =>
    (r.factorial : ℂ)⁻¹ * gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierInteraction D 1 v ^ r * Y))

/-- Each Taylor coefficient uses one exponential factorial for the repeated
interaction insertion. The coefficient formula holds beyond the nilpotence cutoff. -/
theorem referenceLatticeCarrierInsertionPolynomial_coeff
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) (r : ℕ) :
    (referenceLatticeCarrierInsertionPolynomial D v Y).coeff r =
      (r.factorial : ℂ)⁻¹ * gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (referenceLatticeCarrierInteraction D 1 v ^ r * Y) := by
  rw [referenceLatticeCarrierInsertionPolynomial, coeff_trunc, coeff_mk]
  split_ifs with hr
  · rfl
  · rw [referenceLatticeCarrierWardUnitInteraction_pow_eq_zero D v r (Nat.le_of_not_gt hr),
      zero_mul, map_zero, mul_zero]

/-- Evaluation of the polynomial gives the actual finite-carrier insertion
at complex coupling, with the original Gaussian expectation. -/
theorem referenceLatticeCarrierInsertionPolynomial_eval
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) (g : ℂ) :
    (referenceLatticeCarrierInsertionPolynomial D v Y).eval g =
      referenceLatticeCarrierWardInsertion D g v Y := by
  let d := referenceLatticeCarrierWardExpDegree D
  let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let f := PowerSeries.mk fun r =>
    (r.factorial : ℂ)⁻¹ * E (referenceLatticeCarrierInteraction D 1 v ^ r * Y)
  have heval : (referenceLatticeCarrierInsertionPolynomial D v Y).eval g =
      ∑ r ∈ Finset.range d, coeff r f * g ^ r := by
    simpa only [referenceLatticeCarrierInsertionPolynomial, f, E, d, Polynomial.eval₂_id, RingHom.id_apply] using
      (PowerSeries.eval₂_trunc_eq_sum_range g (RingHom.id ℂ) d f)
  rw [heval, referenceLatticeCarrierWardInsertion, ← gaussianExpectationLinearMap_apply]
  change (∑ r ∈ Finset.range d, coeff r f * g ^ r) =
    E (finiteExp d (referenceLatticeCarrierInteraction D g v) * Y)
  rw [referenceLatticeCarrierInteraction_eq_smul D v g, finiteExp, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [f, coeff_mk, smul_pow, smul_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- The ordered partition formula for the connected moment, with the
common denominator `W ∅ ^ m` cleared. In a polynomial coefficient ring
this is a polynomial in the coupling, including at zeros of the vacuum. -/
@[expose] noncomputable def referenceLatticeSourceMomentNumerator
    {R : Type*} [CommRing R] [Algebra ℂ R] {m : ℕ} (W : Finset (Fin m) → R) : R :=
  ∑ k ∈ (Finset.range (m + 1)).erase 0,
    (((-1 : ℂ) ^ (k - 1)) / (k : ℂ)) •
      (W ∅ ^ (m - k) *
        ∑ f : Fin m → Fin k, if Function.Surjective f then
          ∏ j, W (Finset.univ.filter fun i => f i = j) else 0)

theorem referenceLatticeSourceMomentNumerator_map
    {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {m : ℕ} (W : Finset (Fin m) → R) (e : R →ₐ[ℂ] S) :
    e (referenceLatticeSourceMomentNumerator W) =
      referenceLatticeSourceMomentNumerator (fun A => e (W A)) := by
  unfold referenceLatticeSourceMomentNumerator
  simp only [map_sum, map_smul, map_mul, map_pow, apply_ite, map_prod, map_zero]

/-- When the vacuum is nonzero, evaluating the polynomial numerator and
dividing by the indicated power produces the connected logarithmic pairing. -/
theorem referenceLatticeSourceMomentNumerator_div {m : ℕ}
    (W : Finset (Fin m) → ℂ) (hW : W ∅ ≠ 0) :
    referenceLatticeSourceMomentNumerator W / W ∅ ^ m =
      referenceTorus_terminalCoefficient W (W ∅) := by
  rw [referenceTorus_terminalCoefficient, referenceUV_labeledLog_coeff, Fintype.card_fin]
  unfold referenceLatticeSourceMomentNumerator
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  simp only [Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [mul_div_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr (by ext f; simp) fun f _ => ?_
  by_cases hf : Function.Surjective f
  · simp only [if_pos hf]
    apply (div_eq_div_iff (pow_ne_zero _ hW) (pow_ne_zero _ hW)).mpr
    have hpow : W ∅ ^ (m - k) * W ∅ ^ k = W ∅ ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    let u := ∏ j, W (Finset.univ.filter fun i => f i = j)
    change (W ∅ ^ (m - k) * u) * W ∅ ^ k = u * W ∅ ^ m
    rw [mul_right_comm, hpow, mul_comm]
  · simp only [if_neg hf, mul_zero, zero_div]

/-- At a fixed source order, bounding the finitely many unnormalized moments
bounds the connected numerator without any lower bound on the vacuum. -/
theorem referenceLatticeSourceMomentNumerator_norm_le {m : ℕ}
    (W : Finset (Fin m) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ A, ‖W A‖ ≤ M) :
    ‖referenceLatticeSourceMomentNumerator W‖ ≤
      (∑ k ∈ (Finset.range (m + 1)).erase 0,
        ‖(((-1 : ℂ) ^ (k - 1)) / (k : ℂ))‖ * (k : ℝ) ^ m) * M ^ m := by
  unfold referenceLatticeSourceMomentNumerator
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  let T (f : Fin m → Fin k) : ℂ := if Function.Surjective f then
    ∏ j, W (Finset.univ.filter fun i => f i = j) else 0
  have hT (f : Fin m → Fin k) : ‖T f‖ ≤ M ^ k := by
    unfold T
    split_ifs
    · calc
        _ ≤ ∏ _ : Fin k, M := by
          rw [norm_prod]
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hW _)
        _ = _ := by simp
    · simp [pow_nonneg hM]
  have hsum : ‖∑ f, T f‖ ≤ (k : ℝ) ^ m * M ^ k := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun f _ => hT f).trans_eq ?_)
    simp [Fintype.card_fun, Nat.cast_pow, nsmul_eq_mul]
  rw [norm_smul, norm_mul, norm_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖W ∅‖ ^ (m - k) * ‖∑ f, T f‖ ≤ M ^ (m - k) * ((k : ℝ) ^ m * M ^ k) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW ∅) _) hsum
        (norm_nonneg _) (pow_nonneg hM _)
    _ = (k : ℝ) ^ m * M ^ m := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hkm]

/-- A vanishing coefficientwise limit of bounded numerator polynomials
passes to the evaluated connected insertion on any smaller disc with
eventual route-X vacuum control. -/
theorem referenceLatticeSourceQuotient_tendsto_zero_of_polynomialCoefficients
    (F W : ℕ → ℂ[X]) (m : ℕ) {r R M δ : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hδ : 0 < δ)
    (hF : ∀ N z, ‖z‖ = R → ‖(F N).eval z‖ ≤ M)
    (hcoeff : ∀ n, Tendsto (fun N => (F N).coeff n) atTop (𝓝 0))
    (hW : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ ≤ r → δ ≤ ‖(W N).eval z‖) :
    TendstoUniformlyOn (fun N z => (F N).eval z / (W N).eval z ^ m)
      0 atTop (closedBall (0 : ℂ) r) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hsum (p : ℂ[X]) (z : ℂ) :
      (∑' n, coeff n (p : ℂ⟦X⟧) * z ^ n) = p.eval z := by
    have htail (n : ℕ) (hn : n ∉ Finset.range (p.natDegree + 1)) :
        coeff n (p : ℂ⟦X⟧) * z ^ n = 0 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
      simpa using hn
    rw [Polynomial.eval_eq_sum_range, tsum_eq_sum htail]
    simp only [Polynomial.coeff_coe]
  have hF' := ReferenceLatticePowerSeriesEval.tendstoUniformlyOn_tsum_coeff
    (f := fun N => (F N : ℂ⟦X⟧)) (φ := fun _ => 0) hr hrR (B := M)
    (fun N n => by
      rw [Polynomial.coeff_coe, ← le_div_iff₀ (pow_pos hR n)]
      exact referenceLattice_polynomial_coeff_cauchy (F N) n R M hR (hF N))
    (fun n => by simpa only [Polynomial.coeff_coe] using hcoeff n)
  simp only [hsum, zero_mul, tsum_zero] at hF'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF' (ε * δ ^ m) (by positivity), hW]
    with N hN hWn z hz
  have hz' := mem_closedBall_zero_iff.mp hz
  have hn : ‖(F N).eval z‖ < ε * δ ^ m := by simpa only [Pi.zero_apply, dist_zero_left] using hN z hz
  have hd : 0 < ‖(W N).eval z‖ ^ m := pow_pos (hδ.trans_le (hWn z hz')) _
  rw [Pi.zero_apply, dist_zero_left, norm_div, norm_pow, div_lt_iff₀ hd]
  exact hn.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le (hWn z hz') _) hε.le)

end TiltedIsing.Impl.RG
