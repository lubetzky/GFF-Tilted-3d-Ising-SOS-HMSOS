-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionDeletion

/-!
# The finite Kotecký–Preiss theorem

The marked-component convolution determines the Taylor expansion of the ratio obtained by
deleting the root's incompatible polymers. Its Taylor expansion yields the rooted bound
and the exponential identity for the unrooted cluster series.
-/

public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open scoped NNReal ENNReal
open Finset Metric

/-- The partition function as a polynomial in the common multiplier on all activities. -/
@[expose] def polymerPartitionPolynomial {P : Type} (I : PolymerRel P) (w : P → ℂ)
    (S : Finset P) : Polynomial ℂ := by
  classical
  exact ∑ T ∈ S.powerset, if compatibleFamily I T then
    Polynomial.monomial T.card (∏ x ∈ T, w x) else 0

/-- Evaluating the partition polynomial multiplies every activity by the same scalar. -/
theorem eval_polymerPartitionPolynomial {P : Type} (I : PolymerRel P) (w : P → ℂ)
    (S : Finset P) (z : ℂ) :
    (polymerPartitionPolynomial I w S).eval z = finitePolymerPartition I (fun x => z * w x) S := by
  classical
  simp only [polymerPartitionPolynomial, finitePolymerPartition, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : compatibleFamily I T <;>
    simp [h, Finset.prod_mul_distrib, mul_comm]

private theorem coeff_polymerPartitionPolynomial {P : Type} [Fintype P]
    (I : PolymerRel P) (w : P → ℂ) (n : ℕ) :
    (polymerPartitionPolynomial I w Finset.univ).coeff n = polymerPartitionCoeff I w n := by
  classical
  rw [polymerPartitionPolynomial, Polynomial.finsetSum_coeff, polymerPartitionCoeff,
    Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : compatibleFamily I T <;> by_cases hn : T.card = n <;>
    simp [hT, hn, Polynomial.coeff_monomial]

private theorem coeff_zero_polymerPartition {P : Type} [Fintype P]
    (I : PolymerRel P) (w : P → ℂ) : polymerPartitionCoeff I w 0 = 1 := by
  classical
  simp [polymerPartitionCoeff, compatibleFamily]

/-- The partition with a mask is the partition restricted to the sites kept by the mask. -/
theorem finitePolymerPartition_masked {P : Type} (I : PolymerRel P) (w : P → ℂ)
    [DecidableRel I] (r : P) (S : Finset P) (z : ℂ) :
    finitePolymerPartition I (fun x => z * maskedActivity I w r x) S =
      finitePolymerPartition I (fun x => z * w x) (S.filter fun x => ¬ I x r) := by
  classical
  simp only [finitePolymerPartition]
  refine (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset (fun x => ¬ I x r) S))
    (f := fun T => if compatibleFamily I T then ∏ x ∈ T, z * maskedActivity I w r x else 0)
    ?_).symm.trans ?_
  · intro T hT hT'
    have hbad : ∃ x ∈ T, I x r := by
      by_contra! h
      exact hT' (Finset.mem_powerset.mpr fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mp hT hx, h x hx⟩)
    obtain ⟨x, hx, hi⟩ := hbad
    have hp : (∏ y ∈ T, z * maskedActivity I w r y) = 0 :=
      Finset.prod_eq_zero hx (by simp [maskedActivity, hi])
    simp [hp]
  · refine Finset.sum_congr rfl fun T hT => ?_
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hi := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hx)).2
    simp [maskedActivity, hi]

private theorem exists_larger_closedBall_nonzero {q : ℂ → ℂ} (hq : Continuous q)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → q z ≠ 0) :
    ∃ R : ℝ≥0, 1 < R ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (R : ℝ), q z ≠ 0 := by
  let U : Set ℂ := {z | q z ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun hq continuous_const
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ U := fun z hz =>
    h z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  obtain ⟨ε, hε, hU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hu hsub
  rw [thickening_closedBall hε zero_le_one] at hU
  let R : ℝ≥0 := ⟨1 + ε / 2, by linarith⟩
  refine ⟨R, ?_, fun z hz => hU ?_⟩
  · change (1 : ℝ) < 1 + ε / 2
    linarith
  · rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    change dist z 0 ≤ 1 + ε / 2 at hz
    linarith

private theorem polynomial_hasSum (p : Polynomial ℂ) (z : ℂ) :
    HasSum (fun n : ℕ => p.coeff n * z ^ n) (p.eval z) := by
  rw [Polynomial.eval_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [p.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_succ_le (Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))), zero_mul]

private theorem polynomial_summable_norm (p : Polynomial ℂ) (z : ℂ) :
    Summable (fun n : ℕ => ‖p.coeff n * z ^ n‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn => ?_
  rw [p.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_succ_le (Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))), zero_mul,
    norm_zero]

private theorem scalarSeries_terms (p : FormalMultilinearSeries ℂ ℂ ℂ) (z : ℂ) (n : ℕ) :
    p n (fun _ => z) = p.coeff n * z ^ n := by
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp [mul_comm, smul_eq_mul]

private theorem scalarSeries_hasSum {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0}
    (h : HasFPowerSeriesOnBall f p 0 R) {z : ℂ} (hz : ‖z‖₊ < R) :
    HasSum (fun n => p.coeff n * z ^ n) (f z) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact ENNReal.coe_lt_coe.mpr hz
  simpa only [sub_zero, scalarSeries_terms] using h.hasSum_sub hmem

private theorem scalarSeries_summable_norm {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0} (h : HasFPowerSeriesOnBall f p 0 R) {z : ℂ} (hz : ‖z‖₊ < R) :
    Summable (fun n => ‖p.coeff n * z ^ n‖) := by
  simp_rw [← scalarSeries_terms]
  exact p.summable_norm_apply (by
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hz) h.r_le)

private theorem scalarSeries_at_zero {c : ℕ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖₊ < R → Summable (fun n => ‖c n * z ^ n‖))
    {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖₊ < R → HasSum (fun n => c n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let r := R / 2
  have hr : r < R := half_lt_self hR
  have hr0 : 0 < r := half_pos hR
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hcoeff (n : ℕ) (z : ℂ) : p n (fun _ => z) = c n * z ^ n := by
    rw [scalarSeries_terms, FormalMultilinearSeries.coeff_ofScalars]
  refine ⟨r, ?_, ENNReal.coe_pos.mpr hr0, ?_⟩
  · apply p.le_radius_of_summable_norm (r := r)
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      h (r : ℝ) (by simpa using hr)
  · intro z hz
    have hz' : ‖z‖₊ < R := by
      apply lt_trans _ hr
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hz
      exact hz
    change HasSum (fun n => p n (fun _ => z)) (f (0 + z))
    simpa only [zero_add, hcoeff] using hf z hz'

private theorem convolution_coefficients {q d : Polynomial ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hNZ : ∀ z ∈ Metric.closedBall (0 : ℂ) (R : ℝ), q.eval z ≠ 0)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesOnBall (fun z => d.eval z / q.eval z) p 0 R) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), q.coeff i * p.coeff (n - i)) = d.coeff n := by
  let c := fun n => ∑ i ∈ Finset.range (n + 1), q.coeff i * p.coeff (n - i)
  have hc (z : ℂ) (m : ℕ) :
      (∑ i ∈ Finset.range (m + 1), (q.coeff i * z ^ i) * (p.coeff (m - i) * z ^ (m - i))) =
        c m * z ^ m := by
    rw [show c m = _ from rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hs (z : ℂ) (hz : ‖z‖₊ < R) : Summable (fun n => ‖c n * z ^ n‖) := by
    simpa only [hc] using summable_norm_sum_mul_range_of_summable_norm
      (polynomial_summable_norm q z) (scalarSeries_summable_norm hp hz)
  have hC (z : ℂ) (hz : ‖z‖₊ < R) : HasSum (fun n => c n * z ^ n) (d.eval z) := by
    have hnz := hNZ z (by simpa [Metric.mem_closedBall, dist_zero_right] using (NNReal.coe_le_coe.mpr hz.le))
    have h := hasSum_sum_range_mul_of_summable_norm
      (polynomial_summable_norm q z) (scalarSeries_summable_norm hp hz)
    rw [(polynomial_hasSum q z).tsum_eq, (scalarSeries_hasSum hp hz).tsum_eq,
      mul_div_cancel₀ _ hnz] at h
    simpa only [hc] using h
  have h₁ := scalarSeries_at_zero hR hs hC
  have h₂ := scalarSeries_at_zero hR (fun z _ => polynomial_summable_norm d z)
    (fun z _ => polynomial_hasSum d z)
  have he := h₁.eq_formalMultilinearSeries h₂
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he

private theorem eq_of_partition_convolution {q x y : ℕ → ℂ} (h0 : q 0 = 1)
    (h : ∀ n, (∑ i ∈ Finset.range (n + 1), q i * x (n - i)) =
      ∑ i ∈ Finset.range (n + 1), q i * y (n - i)) (n : ℕ) : x n = y n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := h n
    rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, Nat.sub_zero, one_mul, one_mul] at hn
    have he : (∑ i ∈ Finset.range n, q (i + 1) * x (n - (i + 1))) =
        ∑ i ∈ Finset.range n, q (i + 1) * y (n - (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih _ (by have := Finset.mem_range.mp hi; omega)]
    rw [he] at hn
    exact add_left_cancel hn

/-- The rooted coefficients from the marked convolution give the partition ratio on a disc
of radius strictly larger than one. The series converges absolutely throughout that disc. -/
theorem rootedClusterCoeff_hasSum_ratio_of_marked {P : Type} [Fintype P] {I : PolymerRel P}
    [DecidableRel I] (hI : HardCore I) (hmarked : MarkedComponentConvolution) (v : P → ℂ)
    (hnz : ∀ z : ℂ, ‖z‖ ≤ 1 →
      finitePolymerPartition I (fun x => z * v x) Finset.univ ≠ 0) :
    ∃ R : ℝ≥0, 1 < R ∧
      (∀ z : ℂ, ‖z‖₊ < R → finitePolymerPartition I (fun x => z * v x) Finset.univ ≠ 0) ∧
      ∀ (r : P) (z : ℂ), ‖z‖₊ < R → Summable (fun n => ‖rootedClusterCoeff I v r n * z ^ n‖) ∧
      HasSum (fun n => rootedClusterCoeff I v r n * z ^ n)
        (finitePolymerPartition I (fun x => z * v x) (Finset.univ.filter fun x => ¬ I x r) /
          finitePolymerPartition I (fun x => z * v x) Finset.univ) := by
  let q := polymerPartitionPolynomial I v Finset.univ
  obtain ⟨R, hR, hNZ⟩ := exists_larger_closedBall_nonzero q.continuous (by
    simpa only [q, eval_polymerPartitionPolynomial] using hnz)
  refine ⟨R, hR, ?_, fun r z hz => ?_⟩
  · intro z hz
    rw [← eval_polymerPartitionPolynomial]
    exact hNZ z (by simpa [Metric.mem_closedBall, dist_zero_right] using (NNReal.coe_le_coe.mpr hz.le))
  · let d := polymerPartitionPolynomial I (maskedActivity I v r) Finset.univ
    have hR0 : 0 < R := zero_lt_one.trans hR
    have hdiff : DifferentiableOn ℂ (fun z => d.eval z / q.eval z) (Metric.closedBall 0 (R : ℝ)) :=
      d.differentiable.differentiableOn.div q.differentiable.differentiableOn hNZ
    obtain ⟨p, hp⟩ : ∃ p, HasFPowerSeriesOnBall (fun z => d.eval z / q.eval z) p 0 R :=
      ⟨_, hdiff.hasFPowerSeriesOnBall hR0⟩
    have hc (n : ℕ) : p.coeff n = rootedClusterCoeff I v r n := by
      apply eq_of_partition_convolution (q := q.coeff)
      · simpa only [q, coeff_polymerPartitionPolynomial] using coeff_zero_polymerPartition I v
      · intro m
        rw [convolution_coefficients hR0 hNZ hp, show d.coeff m = _ from
          coeff_polymerPartitionPolynomial I (maskedActivity I v r) m]
        simpa only [q, coeff_polymerPartitionPolynomial] using (hmarked P I hI v r m).symm
    refine ⟨?_, ?_⟩
    · simpa only [hc] using scalarSeries_summable_norm hp hz
    · simpa only [hc, d, q, eval_polymerPartitionPolynomial, finitePolymerPartition_masked] using
        scalarSeries_hasSum hp hz

private theorem nonzero_partition_scaled {P : Type} [Fintype P] {I : PolymerRel P}
    [DecidableRel I] (hI : HardCore I) {w : P → ℂ} {a : P → ℝ}
    (hKP : rootedKPCondition I w a) {v : P → ℂ} (hv : ∀ x, ‖v x‖ ≤ ‖w x‖)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    finitePolymerPartition I (fun x => z * v x) Finset.univ ≠ 0 := by
  classical
  apply (finitePolymerPartition_deletion_bound hI hKP (v := fun x => z * v x) ?_ Finset.univ).1
  intro x
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg (v x))).trans (by simpa using hv x)

private theorem rootedSummand_nonneg {P : Type} (I : PolymerRel P) (w : P → ℂ) (r : P)
    (p : Σ n : ℕ, Fin (n + 1) → P) : 0 ≤ rootedSummand I w r p := by
  classical
  unfold rootedSummand
  split_ifs <;> positivity

private theorem sum_rootedSummand_cons {P : Type} [Fintype P] (I : PolymerRel P)
    (w : P → ℂ) (r : P) (n : ℕ) :
    (∑' x : Fin (n + 1) → P, rootedSummand I w r ⟨n, x⟩) =
      ∑ y : Fin n → P, rootedSummand I w r ⟨n, Fin.cons r y⟩ := by
  classical
  rw [tsum_fintype, ← (Fin.consEquiv (fun _ : Fin (n + 1) => P)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_eq_single r]
  · rfl
  · intro q hq
    simp [rootedSummand, hq]

private theorem rootedClusterCoeff_neg_norm {P : Type} [Fintype P] {I : PolymerRel P}
    (hI : HardCore I) (hsign : UrsellAlternatingSign) (w : P → ℂ) (r : P) (n : ℕ) :
    rootedClusterCoeff I (fun x => -(‖w x‖ : ℂ)) r n =
      Complex.ofReal (∑' x : Fin (n + 1) → P, rootedSummand I w r ⟨n, x⟩) := by
  classical
  rw [sum_rootedSummand_cons, Complex.ofReal_sum, rootedClusterCoeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hsign P I hI n (Fin.cons r y), Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin, rootedSummand, Fin.cons_zero, ite_true, Fin.cons_succ,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_prod]
  have hpow : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [mul_mul_mul_comm, hpow, one_mul, one_div, div_eq_mul_inv, mul_comm]

private theorem rootedClusterBound_of_sign_and_marked {P : Type} [Fintype P]
    {I : PolymerRel P} [DecidableRel I] (hI : HardCore I) (hsign : UrsellAlternatingSign)
    (hmarked : MarkedComponentConvolution) {w : P → ℂ} {a : P → ℝ}
    (hKP : rootedKPCondition I w a) : rootedClusterBound I w a := by
  intro r
  let v := fun x => -(‖w x‖ : ℂ)
  have hv (x : P) : ‖v x‖ ≤ ‖w x‖ := by simp [v]
  obtain ⟨R, hR, _, hseries⟩ := rootedClusterCoeff_hasSum_ratio_of_marked hI hmarked v
    (nonzero_partition_scaled hI hKP hv)
  have hOne : ‖(1 : ℂ)‖₊ < R := by simpa using hR
  obtain ⟨hsNorm, hs⟩ := hseries r 1 hOne
  let b := fun n => ∑' x : Fin (n + 1) → P, rootedSummand I w r ⟨n, x⟩
  have hb (n : ℕ) : 0 ≤ b n := tsum_nonneg fun x => rootedSummand_nonneg I w r ⟨n, x⟩
  have hcoeff (n : ℕ) : rootedClusterCoeff I v r n = (b n : ℂ) :=
    rootedClusterCoeff_neg_norm hI hsign w r n
  have hsb : Summable b := by
    simpa only [hcoeff, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hb _)] using hsNorm
  have hroot : Summable (rootedSummand I w r) :=
    (summable_sigma_of_nonneg (rootedSummand_nonneg I w r)).2
      ⟨fun _ => Summable.of_finite, hsb⟩
  refine ⟨hroot, ?_⟩
  rw [hroot.tsum_sigma]
  change ∑' n, b n ≤ Real.exp (a r)
  have he := hs.tsum_eq
  simp only [hcoeff, one_pow, mul_one, ← Complex.ofReal_tsum] at he
  rw [← abs_of_nonneg (tsum_nonneg hb), ← Real.norm_eq_abs, ← Complex.norm_real, he]
  simpa only [one_mul] using finitePolymerPartition_neighbourhood_bound hI hKP hv r

private theorem finiteClusterTerm_mul_succ {P : Type} [Fintype P] (I : PolymerRel P)
    (w : P → ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * finiteClusterTerm I w Finset.univ n =
      ∑ r : P, w r * rootedClusterCoeff I w r n := by
  classical
  rw [finiteClusterTerm, tsum_fintype, Finset.mul_sum,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) => P)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rootedClusterCoeff, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : (Fin.consEquiv (fun _ : Fin (n + 1) => P)) (r, y) = Fin.cons r y := rfl
  simp only [he, finiteClusterSummand, Finset.mem_univ, implies_true, ite_true,
    clusterSummand, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

private theorem exp_finiteClusterSeries_of_marked {P : Type} [Fintype P]
    {I : PolymerRel P} [DecidableRel I] (hI : HardCore I)
    (hmarked : MarkedComponentConvolution) {w : P → ℂ} {a : P → ℝ}
    (hKP : rootedKPCondition I w a) :
    Complex.exp (finiteClusterSeries I w Finset.univ) = finitePolymerPartition I w Finset.univ := by
  classical
  obtain ⟨R, hR, hNZ, hseries⟩ := rootedClusterCoeff_hasSum_ratio_of_marked hI hmarked w
    (nonzero_partition_scaled hI hKP (fun _ => le_rfl))
  let ρ : ℝ≥0 := ⟨(1 + (R : ℝ)) / 2, by positivity⟩
  have hR' : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hρ : (1 : ℝ) < ρ := by
    change (1 : ℝ) < (1 + (R : ℝ)) / 2
    linarith
  have hρR : ρ < R := by
    apply NNReal.coe_lt_coe.mp
    change (1 + (R : ℝ)) / 2 < (R : ℝ)
    linarith
  let U := Metric.ball (0 : ℂ) (ρ : ℝ)
  have hU : IsOpen U := Metric.isOpen_ball
  have hConn : IsPreconnected U := (convex_ball (0 : ℂ) (ρ : ℝ)).isPreconnected
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self (zero_lt_one.trans hρ)
  have h1 : (1 : ℂ) ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using hρ
  have hsmall (z : ℂ) (hz : z ∈ U) : ‖z‖₊ < ρ := NNReal.coe_lt_coe.mp (by
    simpa [U, Metric.mem_ball, dist_zero_right] using hz)
  let Q := fun z => finitePolymerPartition I (fun x => z * w x) Finset.univ
  let D := fun z => ∑ r : P, w r * finitePolymerPartition I (fun x => z * w x)
    (Finset.univ.filter fun x => ¬ I x r)
  let A := finiteClusterTerm I w Finset.univ
  let C := fun z : ℂ => ∑' n : ℕ, A n * z ^ (n + 1)
  let g := fun n z => (∑ r : P, w r * rootedClusterCoeff I w r n) * z ^ n
  let b := fun n : ℕ => ∑ r : P, ‖w r‖ * ‖rootedClusterCoeff I w r n * (ρ : ℝ) ^ n‖
  have hb : Summable b := by
    apply summable_sum (s := Finset.univ)
    intro r _
    exact ((hseries r (ρ : ℝ) (by simpa using hρR)).1).mul_left _
  have hg (n : ℕ) (z : ℂ) : HasDerivAt (fun t => A n * t ^ (n + 1)) (g n z) z := by
    convert (hasDerivAt_pow (n + 1) z).const_mul (A n) using 1
    simp only [g, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← finiteClusterTerm_mul_succ,
      A, mul_assoc, mul_comm]
  have hgb (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖g n z‖ ≤ b n := by
    simp only [g, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [mul_assoc, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ρ.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (NNReal.coe_le_coe.mpr (hsmall z hz).le) n) (norm_nonneg _)
  have hg0 : Summable (fun n : ℕ => A n * (0 : ℂ) ^ (n + 1)) := by simp
  have hC (z : ℂ) (hz : z ∈ U) : HasDerivAt C (D z / Q z) z := by
    have hsum : HasSum (fun n => g n z) (D z / Q z) := by
      simp only [D, Finset.sum_div]
      have h := hasSum_sum (s := (Finset.univ : Finset P)) fun r _ =>
        ((hseries r z ((hsmall z hz).trans hρR)).2).mul_left (w r)
      simpa only [g, Finset.sum_mul, mul_assoc, mul_div_assoc, Q] using h
    rw [← hsum.tsum_eq]
    exact hasDerivAt_tsum_of_isPreconnected hb hU hConn (fun n z _ => hg n z) hgb h0 hg0 hz
  let F := fun z => Q z * Complex.exp (-C z)
  have hF (z : ℂ) (hz : z ∈ U) : HasDerivAt F 0 z := by
    have hnz : Q z ≠ 0 := hNZ z ((hsmall z hz).trans hρR)
    have h := (hasDerivAt_finitePolymerPartition hI w z).mul (hC z hz).neg.cexp
    convert h using 1
    change 0 = D z * Complex.exp (-C z) + Q z * (Complex.exp (-C z) * -(D z / Q z))
    field_simp
    ring
  have hQ0 : Q 0 = 1 := by
    rw [← show (polymerPartitionPolynomial I w Finset.univ).eval 0 = Q 0 from
      eval_polymerPartitionPolynomial I w Finset.univ 0, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_polymerPartitionPolynomial, coeff_zero_polymerPartition]
  have hF0 : F 0 = 1 := by simp [F, C, hQ0]
  have heq : U.EqOn F (fun _ => (1 : ℂ)) :=
    hU.eqOn_of_deriv_eq hConn (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const 1) (fun z hz => by rw [(hF z hz).deriv, deriv_const]) h0 hF0
  have he := heq h1
  change Q 1 * Complex.exp (-C 1) = 1 at he
  rw [Complex.exp_neg] at he
  have hf : Q 1 = Complex.exp (C 1) :=
    (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa only [div_eq_mul_inv] using he)
      |>.trans (one_mul _)
  simpa only [C, Q, A, one_pow, mul_one, one_mul, finiteClusterSeries] using hf.symm

/-- Finite Kotecký–Preiss theorem from the alternating Ursell sign and the marked-component
convolution (Friedli–Velenik, Theorem 5.4 and Proposition 5.3). -/
theorem finiteKoteckyPreiss_of_sign_and_marked : UrsellAlternatingSign →
    MarkedComponentConvolution → FiniteKoteckyPreiss := by
  classical
  intro hsign hmarked P _ I w a hI _ hKP
  exact ⟨rootedClusterBound_of_sign_and_marked hI hsign hmarked hKP,
    exp_finiteClusterSeries_of_marked hI hmarked hKP⟩

end TiltedIsing.Impl.ClusterExpansion
