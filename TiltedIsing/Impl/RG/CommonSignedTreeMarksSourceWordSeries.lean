-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordMajorant

/-! # The based first-step source series in ordered coordinates -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal BigOperators

private theorem sourceWords_degreeDiag {F : Finset CoefficientRgEdge} (m : ℕ)
    (A : CoefficientRgFiniteSource F) (w : FirstBulkSourceMultiIndex → ℂ) :
    (sourceWordsMultilinear w : ContinuousMultilinearMap ℂ
      (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ) (fun _ => A) =
    ∑' μ : FirstBulkSourceMultiIndex,
      if μ.sum (fun _ k => k) = m then w μ * coefficientRgFirstStepSourceMonomial A μ else 0 := by
  classical
  let f (μ : FirstBulkSourceMultiIndex) := w μ * coefficientRgFirstStepSourceMonomial A μ
  let j (e : Fin m → F) : Fin m → CoefficientRgEdge := Subtype.val ∘ e
  have hj : Function.Injective j := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  let g (e : Fin m → CoefficientRgEdge) := sourceWordFactor e * f (counts e)
  have hvanish (e : Fin m → CoefficientRgEdge) (he : e ∉ Set.range j) : g e = 0 := by
    have hu : ¬ (counts e).support ⊆ F := by
      intro hu
      exact he ⟨fun i => ⟨e i, hu (mem_counts_support e i)⟩, rfl⟩
    simp [g, f, sourceMonomial_eq_zero_of_unsupported A _ hu]
  have hs : Summable fun e => ‖g e‖ := summable_of_ne_finset_zero
    (s := Finset.univ.image j) (fun e he => by
      rw [hvanish e (fun ⟨u, hu⟩ => he (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)),
        norm_zero])
  have hsub : (∑' e : Set.range j, g e.val) = ∑' e, g e := by
    rw [tsum_subtype]
    apply tsum_congr
    intro e
    by_cases h : e ∈ Set.range j
    · simp [h]
    · simp [h, hvanish e h]
  rw [sourceWordsMultilinear_diag, ← tsum_sourceWords_eq_monomialDegree_of_summable m f hs,
    ← hsub, ← (Equiv.ofInjective j hj).tsum_eq (fun e : Set.range j => g e.val), tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  change _ = sourceWordFactor (j e) * (w (counts (j e)) *
    coefficientRgFirstStepSourceMonomial A (counts (j e)))
  rw [sourceMonomial_counts_of_supported A e]
  ring

/-- At a radius with absolute based monomial mass the actual outer
source function has the power series of ordered coefficients. -/
theorem sourceWords_hasFPowerSeriesOnBall_of_weightedCoefficients
    (F : Finset CoefficientRgEdge) (w : FirstBulkSourceMultiIndex → ℂ)
    (hzero : w 0 = 0) {R : ℝ} (hR : 0 < R)
    (hcoeff : Summable fun μ : FirstBulkSourceMultiIndex =>
      if μ.support ⊆ F then ‖w μ‖ * R ^ μ.sum (fun _ k => k) else 0) :
    HasFPowerSeriesOnBall (coefficientRgFirstStepUltravioletSource (fun _ => w) F)
      (fun _ => sourceWordsMultilinear w) 0 (ENNReal.ofReal R) := by
  classical
  let L (m : ℕ) (_ : Unit) : ContinuousMultilinearMap ℂ
      (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ := sourceWordsMultilinear w
  have hW := sourceWords_summable_of_weightedCoefficients F w hR.le hcoeff
  have hparts := (summable_sigma_of_nonneg (fun (u : Σ m : ℕ, Fin m → F) =>
    mul_nonneg (norm_nonneg (w (counts (Subtype.val ∘ u.2)) *
      sourceWordFactor (Subtype.val ∘ u.2))) (pow_nonneg hR.le u.1))).mp hW
  have hL0 : Summable fun m => ‖L m ()‖ * R ^ m :=
    (hparts.2.congr (fun _ => tsum_fintype _)).of_nonneg_of_le
      (fun _ => by positivity) fun m => by
        change ‖L m ()‖ * R ^ m ≤ ∑ e : Fin m → F,
          ‖w (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e)‖ * R ^ m
        simp only [norm_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (norm_sourceWordsMultilinear_le w) (pow_nonneg hR.le m)
  have hL := (Equiv.sigmaUnique ℕ (fun _ => Unit)).summable_iff.mpr hL0
  have hp := coefficientRgSource_hasFPowerSeriesOnBall_of_normMajorant L hR hL
  -- The sums agree locally, where both orders of summation are absolute.
  have hfEq : (fun A : CoefficientRgFiniteSource F =>
      ∑' u : Σ m : ℕ, Unit, L u.1 u.2 (fun _ => A)) =
      (fun A : CoefficientRgFiniteSource F =>
        ∑' m, sourceWordsMultilinear w (fun _ : Fin m => A)) := by
    funext A
    exact (Equiv.sigmaUnique ℕ (fun _ => Unit)).tsum_eq
      (fun m => sourceWordsMultilinear w (fun _ : Fin m => A))
  apply (show HasFPowerSeriesOnBall (fun A : CoefficientRgFiniteSource F =>
      ∑' m, sourceWordsMultilinear w (fun _ : Fin m => A))
      (fun _ => sourceWordsMultilinear w) 0 (ENNReal.ofReal R) from by
    simpa [L, hfEq] using hp).congr
  intro A hA
  have hAn : ‖A‖ < R := by
    simpa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA
  let f (μ : FirstBulkSourceMultiIndex) := w μ * coefficientRgFirstStepSourceMonomial A μ
  have hs : Summable fun μ => ‖f μ‖ := hcoeff.of_nonneg_of_le (fun _ => norm_nonneg _) fun μ => by
    by_cases hF : μ.support ⊆ F
    · rw [if_pos hF]
      unfold f coefficientRgFirstStepSourceMonomial
      rw [norm_mul, norm_prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro b hb
      rw [dif_pos (hF hb), norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm A _).trans hAn.le) _
    · simp [f, sourceMonomial_eq_zero_of_unsupported A μ hF, hF]
  let deg (μ : FirstBulkSourceMultiIndex) := μ.sum (fun _ k => k)
  let E := Equiv.sigmaFiberEquiv deg
  have hf := E.summable_iff.mpr hs.of_norm
  simp_rw [sourceWords_degreeDiag]
  unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
  calc
    _ = ∑' μ, f μ := by
      calc
        _ = ∑' m, ∑' μ : ↑({μ | deg μ = m} : Set FirstBulkSourceMultiIndex), f μ.val := by
          apply tsum_congr
          intro m
          rw [tsum_subtype]
          exact tsum_congr fun μ => by
            change (if deg μ = m then f μ else 0) =
              ({μ | deg μ = m} : Set FirstBulkSourceMultiIndex).indicator f μ
            by_cases h : deg μ = m <;> simp [h]
        _ = ∑' p, (f ∘ E) p := hf.tsum_sigma.symm
        _ = _ := E.tsum_eq f
    _ = _ := tsum_congr fun μ => by
      by_cases h : μ = 0 <;> simp [f, h, hzero]

end TiltedIsing.Impl.RG.P188
