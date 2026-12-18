-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Summing the pure-reference two-history derivatives -/

public section

open scoped ENNReal
open Set Metric

namespace TiltedIsing.Impl.RG

private theorem criticalQuartic_sub_le_of_increment_bound (u : ℕ → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hinc : ∀ k, |u (k + 1) - u k| ≤ L * criticalTailRatio ^ k)
    {k j : ℕ} (hkj : k ≤ j) :
    |u j - u k| ≤ criticalFlowHistoryDecayConstant * L * criticalTailRatio ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have ht (n : ℕ) : |u (k + n) - u k| ≤
      (L * criticalTailRatio ^ k) * ∑ i ∈ Finset.range n, criticalTailRatio ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have he : u (k + (n + 1)) - u k =
          (u (k + n) - u k) + (u (k + n + 1) - u (k + n)) := by
        rw [← Nat.add_assoc]
        ring
      rw [he]
      apply (abs_add_le _ _).trans
      exact add_le_add ih (by rw [mul_assoc, ← pow_add]; exact hinc (k + n))
  have hs : (∑ i ∈ Finset.range n, criticalTailRatio ^ i) ≤ criticalFlowHistoryDecayConstant := by
    change _ ≤ (1 - criticalTailRatio)⁻¹
    rw [← tsum_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one]
    exact (summable_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one).sum_le_tsum
      _ (fun i _ => pow_nonneg criticalTailRatio_pos.le i)
  exact (ht n).trans ((mul_le_mul_of_nonneg_left hs
    (mul_nonneg hL (pow_nonneg criticalTailRatio_pos.le _))).trans_eq (by ring))

private theorem causalReferenceBeta_congr_prefix
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    {l l' : ℕ → ℝ} (j : ℕ) (h : ∀ k ≤ j, l k = l' k) :
    sourceCausalReferenceBeta D initial l j = sourceCausalReferenceBeta D initial l' j := by
  let R := sourceCriticalNormalization D initial l
  let R' := sourceCriticalNormalization D initial l'
  have hz (k : ℕ) (hk : k ≤ j + 1) : R.z k = R'.z k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [R.z_zero, R'.z_zero]
      | succ n =>
        have hn := Nat.le_of_succ_le_succ hk
        rw [(R.step n).1, (R'.step n).1]
        change criticalReferenceScalarReadout D n (criticalReferenceUnrescaled D initial
          (criticalExtendPrefix fun i : Fin (n + 1) => l i.val)
          (criticalExtendPrefix fun i : Fin (n + 1) => R.z i.val) n) =
          criticalReferenceScalarReadout D n (criticalReferenceUnrescaled D initial
            (criticalExtendPrefix fun i : Fin (n + 1) => l' i.val)
            (criticalExtendPrefix fun i : Fin (n + 1) => R'.z i.val) n)
        rw [criticalReferenceUnrescaled_congr_prefix D initial n]
        · intro k hk
          simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
          exact h k (hk.trans hn)
        · intro k hk
          simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
          exact ih k (Nat.lt_succ_of_le hk) (hk.trans hn |>.trans (Nat.le_succ j))
  change ((criticalReferenceUnrescaled D initial l R.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j =
    ((criticalReferenceUnrescaled D initial l' R'.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + R'.z (j + 1)) ^ 2 - l' j
  rw [criticalReferenceUnrescaled_congr_prefix D initial j h
    (fun k hk => hz k (hk.trans (Nat.le_succ _))), hz (j + 1) le_rfl, h j le_rfl]

/-- The finite-prefix map of the pure causal reference beta. Changing
the extension past the last history coordinate leaves the beta unchanged
(§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def coefficientRgCausalReferencePrefixBeta
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ) (j : ℕ)
    (v : Fin (j + 1) → ℝ) : ℝ :=
  sourceCausalReferenceBeta D initial (criticalExtendPrefix v) j

/-- The finite-prefix map evaluates the actual reference beta on a full history. -/
theorem coefficientRgCausalReferencePrefixBeta_eq
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ) (j : ℕ) (l : ℕ → ℝ) :
    coefficientRgCausalReferencePrefixBeta D initial j (fun k => l k.val) =
      sourceCausalReferenceBeta D initial l j :=
  causalReferenceBeta_congr_prefix D initial j
    (fun _ hk => dite_eq_left (Nat.lt_succ_of_le hk))

/-- The constant-history complex estimate and the signed real-axis
identity give the diagonal difference used by the reference telescope
(§5.4.2 [`sec:critical-flow`]). The contour radius is the same at every constant
history in the small real interval. -/
theorem coefficientRgCausalReferencePrefixBeta_diagonal_difference_of_complexBound
    (D : AdaptedInfraredCutoffData)
    (initial : Fin 2 → (ℝ × ℝ) → ℂ) (j : ℕ) (F : ℂ → ℂ)
    {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C)
    (hreal : ∀ t : ℝ, |t| ≤ e →
      F (t : ℂ) = (coefficientRgCausalReferencePrefixBeta D initial j (fun _ => t) : ℂ))
    (hanalytic : ∀ z : ℂ, ‖z‖ ≤ e → DiffContOnCl ℂ F (ball z e))
    (hcomplex : ∀ z : ℂ, ‖z‖ ≤ 2 * e →
      ‖F z‖ ≤ C * ‖z‖ ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)))
    {t t' : ℝ} (ht : |t| ≤ e) (ht' : |t'| ≤ e) :
    |coefficientRgCausalReferencePrefixBeta D initial j (fun _ => t') -
      coefficientRgCausalReferencePrefixBeta D initial j (fun _ => t)| ≤
      (4 * C) * e * criticalTailRatio ^ j * |t' - t| := by
  let S := segment ℝ (t : ℂ) (t' : ℂ)
  have hS : S ⊆ closedBall (0 : ℂ) e := by
    apply (convex_closedBall (0 : ℂ) e).segment_subset
    · simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using ht
    · simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using ht'
  have hdec : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) ≤ criticalTailRatio ^ j := by
    rw [criticalTailRatio_pow_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    norm_num [criticalHistoryExponent]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hc (z : ℂ) (hz : z ∈ S) : DiffContOnCl ℂ F (ball z e) :=
    hanalytic z (mem_closedBall_zero_iff.mp (hS hz))
  have hderiv (z : ℂ) (hz : z ∈ S) : ‖deriv F z‖ ≤ (4 * C) * e * criticalTailRatio ^ j := by
    have hbound (w : ℂ) (hw : w ∈ sphere z e) :
        ‖F w‖ ≤ C * (2 * e) ^ 2 * criticalTailRatio ^ j := by
      have hdist : ‖w - z‖ = e := by rwa [← dist_eq_norm]
      have hw' : ‖w‖ ≤ 2 * e := by
        calc
          _ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
          _ ≤ e + e := add_le_add hdist.le (mem_closedBall_zero_iff.mp (hS hz))
          _ = _ := by ring
      exact (hcomplex w hw').trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) hC)
          hdec (Real.rpow_nonneg (by norm_num) _) (by positivity))
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he (hc z hz) hbound).trans_eq ?_
    field_simp
    ring
  have hdiff (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℂ F z :=
    (hc z hz).differentiableAt isOpen_ball (mem_ball_self he)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (convex_segment (t : ℂ) (t' : ℂ)) (left_mem_segment ℝ (t : ℂ) (t' : ℂ))
    (right_mem_segment ℝ (t : ℂ) (t' : ℂ))
  rw [hreal t ht, hreal t' ht'] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

private theorem referencePrefix_linear_apply {j : ℕ}
    (L : (Fin (j + 1) → ℝ) →L[ℝ] ℝ) (v : Fin (j + 1) → ℝ) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  have hv : (∑ k : Fin (j + 1), v k • Pi.single k (1 : ℝ)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The reference telescope in §5.4.2 [`sec:critical-flow`] closes the Lipschitz
bound on the actual finite-prefix beta. The two derivative inputs
measure a single history mark and its variation along the real box.
The diagonal clause is the one-variable constant-history comparison.
The resulting coefficient is uniform in the terminal prefix. -/
theorem coefficientRgCausalReferenceBeta_difference_of_prefixDerivatives
    (D : AdaptedInfraredCutoffData)
    (initial : Fin 2 → (ℝ × ℝ) → ℂ) (j : ℕ)
    {e r θ A B E : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθr : θ < criticalTailRatio)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    {H H' : SourceCriticalHistory}
    (hH : SourceCriticalHistorySmall H e r) (hH' : SourceCriticalHistorySmall H' e r)
    (h₀ : H.lambda 0 = H'.lambda 0) :
    let f := coefficientRgCausalReferencePrefixBeta D initial j
    let S := closedBall (0 : Fin (j + 1) → ℝ) e
    (∀ v ∈ S, DifferentiableAt ℝ f v) →
    (∀ v ∈ S, ∀ k : Fin (j + 1),
      |fderiv ℝ f v (Pi.single k 1)| ≤ A * e * θ ^ (j - k.val)) →
    (∀ v ∈ S, ∀ v' ∈ S, ∀ k : Fin (j + 1),
      |fderiv ℝ f v' (Pi.single k 1) - fderiv ℝ f v (Pi.single k 1)| ≤
        B * θ ^ (j - k.val) * ‖v' - v‖) →
    (∀ t t' : ℝ, |t| ≤ e → |t'| ≤ e →
      |f (fun _ => t') - f (fun _ => t)| ≤ E * e * criticalTailRatio ^ j * |t' - t|) →
    let c := criticalFlowHistoryDecayConstant
    criticalFlowHistoryWeight j *
      |sourceCausalReferenceBeta D initial H'.lambda j -
        sourceCausalReferenceBeta D initial H.lambda j| ≤
      ((A * c + B * c ^ 2) * (1 - θ / criticalTailRatio)⁻¹ + E * c) *
        e * (sourceCriticalHistoryDistance H H').toReal := by
  intro f S hdiff hfirst hmixed hdiag c
  let d := (sourceCriticalHistoryDistance H H').toReal
  obtain ⟨hd, _, hlambda⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hr hH hH' h₀
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have he : 0 ≤ e := (abs_nonneg _).trans (hH.1 0)
  have hsup (k : ℕ) : |H'.lambda k - H.lambda k| ≤ c * d := by
    simpa only [coefficientRgComplexHistoryOfReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hlambda k
  have hscale (k : ℕ) {x L : ℝ} (h : criticalFlowHistoryWeight k * |x| ≤ L) :
      |x| ≤ L * criticalTailRatio ^ k := by
    calc
      _ = (criticalFlowHistoryWeight k * |x|) * criticalTailRatio ^ k := by
        rw [mul_right_comm, criticalFlowHistoryWeight_mul_ratio, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg criticalTailRatio_pos.le _)
  have hbase (G : SourceCriticalHistory) (hG : SourceCriticalHistorySmall G e r) (k : ℕ) :
      |G.lambda (k + 1) - G.lambda k| ≤ r * criticalTailRatio ^ k :=
    hscale k ((le_csSup G.lambdaIncrementWeightedBounded ⟨k, rfl⟩).trans hG.2.2.1)
  let u := fun k => H'.lambda k - H.lambda k
  have hu (k : ℕ) : |u (k + 1) - u k| ≤ d * criticalTailRatio ^ k := by
    apply hscale
    have hk : ENNReal.ofReal (criticalFlowHistoryWeight k *
        max ‖H.q k - H'.q k‖
          |(H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k)|) ≤
        ENNReal.ofReal d := by
      rw [ENNReal.ofReal_toReal hd.ne]
      exact le_iSup (fun k => ENNReal.ofReal (criticalFlowHistoryWeight k *
        max ‖H.q k - H'.q k‖
          |(H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k)|)) k
    rw [show u (k + 1) - u k = -((H.lambda (k + 1) - H.lambda k) -
      (H'.lambda (k + 1) - H'.lambda k)) by dsimp [u]; ring, abs_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (criticalFlowHistoryWeight_positive k).le).trans
      ((ENNReal.ofReal_le_ofReal_iff hd₀).mp hk)
  let v (G : SourceCriticalHistory) : Fin (j + 1) → ℝ := fun k => G.lambda k
  let a (G : SourceCriticalHistory) : Fin (j + 1) → ℝ := fun k => G.lambda k - G.lambda j
  let w (G : SourceCriticalHistory) (t : ℝ) : Fin (j + 1) → ℝ :=
    (fun _ => G.lambda j) + t • a G
  have ha (k : Fin (j + 1)) : |a H k| ≤ c * r * criticalTailRatio ^ k.val := by
    conv_lhs => change |H.lambda k - H.lambda j|; rw [abs_sub_comm]
    exact criticalQuartic_sub_le_of_increment_bound H.lambda hr (hbase H hH) (Nat.le_of_lt_succ k.isLt)
  have hadiff (k : Fin (j + 1)) : |a H' k - a H k| ≤ c * d * criticalTailRatio ^ k.val := by
    rw [show a H' k - a H k = u k - u j by dsimp [a, u]; ring, abs_sub_comm]
    exact criticalQuartic_sub_le_of_increment_bound u hd₀ hu (Nat.le_of_lt_succ k.isLt)
  have hw (G : SourceCriticalHistory) (t : ℝ) (k : Fin (j + 1)) :
      w G t k = (1 - t) * G.lambda j + t * G.lambda k := by
    change G.lambda j + t * (G.lambda k - G.lambda j) = _
    ring
  have hmem (G : SourceCriticalHistory) (hG : SourceCriticalHistorySmall G e r)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : w G t ∈ S := by
    change dist (w G t) 0 ≤ e
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg he).mpr
    intro k
    rw [Real.norm_eq_abs, hw]
    calc
      _ ≤ |(1 - t) * G.lambda j| + |t * G.lambda k| := abs_add_le _ _
      _ ≤ e := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
        exact (add_le_add (mul_le_mul_of_nonneg_left (hG.1 _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hG.1 _) ht.1)).trans_eq (by ring)
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖w H' t - w H t‖ ≤ c * d := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc hd₀)).mpr
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs, hw, hw, show
      ((1 - t) * H'.lambda j + t * H'.lambda k) - ((1 - t) * H.lambda j + t * H.lambda k) =
        (1 - t) * u j + t * u k by dsimp [u]; ring]
    calc
      _ ≤ |(1 - t) * u j| + |t * u k| := abs_add_le _ _
      _ ≤ c * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
        exact (add_le_add (mul_le_mul_of_nonneg_left (hsup _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hsup _) ht.1)).trans_eq (by ring)
  let g (t : ℝ) := f (w H' t) - f (w H t)
  let M := (A * c + B * c ^ 2) * e * d
  let K := (1 - θ / criticalTailRatio)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (fderiv ℝ f (w H' t) (a H') - fderiv ℝ f (w H t) (a H)) t := by
    have hline (G : SourceCriticalHistory) : HasDerivAt (w G) (a G) t := by
      simpa only [w, one_smul] using
        ((hasDerivAt_id' t).smul_const (a G)).const_add (fun _ : Fin (j + 1) => G.lambda j)
    exact ((hdiff _ (hmem H' hH' ht)).hasFDerivAt.comp_hasDerivAt t (hline H')).sub
      ((hdiff _ (hmem H hH ht)).hasFDerivAt.comp_hasDerivAt t (hline H))
  have hg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (w H' t) (a H') - fderiv ℝ f (w H t) (a H)‖ ≤
        M * (K * criticalTailRatio ^ j) := by
    rw [referencePrefix_linear_apply, referencePrefix_linear_apply, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hterm (k : Fin (j + 1)) :
        ‖a H' k * fderiv ℝ f (w H' t) (Pi.single k 1) -
          a H k * fderiv ℝ f (w H t) (Pi.single k 1)‖ ≤ M * (θ ^ (j - k.val) * criticalTailRatio ^ k.val) := by
      have hpow : 0 ≤ criticalTailRatio ^ k.val := pow_nonneg criticalTailRatio_pos.le _
      let b := fderiv ℝ f (w H t) (Pi.single k 1)
      let b' := fderiv ℝ f (w H' t) (Pi.single k 1)
      change ‖a H' k * b' - a H k * b‖ ≤ _
      rw [show a H' k * b' - a H k * b =
        (a H' k - a H k) * b' + a H k * (b' - b) by ring]
      calc
        _ ≤ |a H' k - a H k| * |b'| + |a H k| * |b' - b| := by
          simpa only [Real.norm_eq_abs, abs_mul] using
            norm_add_le ((a H' k - a H k) * b') (a H k * (b' - b))
        _ ≤ (c * d * criticalTailRatio ^ k.val) * (A * e * θ ^ (j - k.val)) +
            (c * r * criticalTailRatio ^ k.val) * (B * θ ^ (j - k.val) * (c * d)) :=
          add_le_add
            (mul_le_mul (hadiff k) (hfirst _ (hmem H' hH' ht) k) (abs_nonneg _) (by positivity))
            (mul_le_mul (ha k) ((hmixed _ (hmem H hH ht) _ (hmem H' hH' ht) k).trans
              (mul_le_mul_of_nonneg_left (hpath ht) (by positivity))) (abs_nonneg _) (by positivity))
        _ ≤ M * (θ ^ (j - k.val) * criticalTailRatio ^ k.val) := by
          have hBterm := mul_le_mul_of_nonneg_left hH.2.2.2
            (show 0 ≤ c * c * B * d * (θ ^ (j - k.val) * criticalTailRatio ^ k.val) by positivity)
          dsimp only [M]
          nlinarith only [hBterm]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => θ ^ (j - k) * criticalTailRatio ^ k)]
    exact mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hθ criticalTailRatio_pos hθr j) hM
  have hsegment := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hg t ht).hasDerivWithinAt) (fun t ht => hg' t ⟨ht.1, ht.2.le⟩)
  have hv (G : SourceCriticalHistory) : w G 1 = v G := by
    funext k
    rw [hw]
    ring
  have hv₀ (G : SourceCriticalHistory) : w G 0 = fun _ => G.lambda j := by
    funext k
    rw [hw]
    ring
  have hj : g 1 = sourceCausalReferenceBeta D initial H'.lambda j -
      sourceCausalReferenceBeta D initial H.lambda j := by
    simp only [g, hv, v, f, coefficientRgCausalReferencePrefixBeta_eq]
  have hflat : |g 0| ≤ E * e * criticalTailRatio ^ j * (c * d) := by
    simp only [g, hv₀]
    exact (hdiag _ _ (hH.1 j) (hH'.1 j)).trans
      (mul_le_mul_of_nonneg_left (hsup j) (mul_nonneg (mul_nonneg hE he)
        (pow_nonneg criticalTailRatio_pos.le _)))
  rw [← hj]
  have hsum : |g 1| ≤ M * (K * criticalTailRatio ^ j) +
      E * e * criticalTailRatio ^ j * (c * d) := by
    have h' : |g 1 - g 0| ≤ M * (K * criticalTailRatio ^ j) := by
      simpa only [Real.norm_eq_abs] using hsegment
    exact (show |g 1| ≤ |g 1 - g 0| + |g 0| by
      simpa only [sub_add_cancel] using abs_add_le (g 1 - g 0) (g 0)).trans
        (add_le_add h' hflat)
  calc
    _ ≤ criticalFlowHistoryWeight j * (M * (K * criticalTailRatio ^ j) +
        E * e * criticalTailRatio ^ j * (c * d)) :=
      mul_le_mul_of_nonneg_left hsum (criticalFlowHistoryWeight_positive j).le
    _ = _ := by
      rw [show M * (K * criticalTailRatio ^ j) + E * e * criticalTailRatio ^ j * (c * d) =
        ((M * K) + E * e * (c * d)) * criticalTailRatio ^ j by ring,
        mul_left_comm, criticalFlowHistoryWeight_mul_ratio, mul_one]
      dsimp only [M, K]
      ring

end TiltedIsing.Impl.RG
