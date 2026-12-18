-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryIntegrability
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarHistoryLineMass
import TiltedIsing.Impl.Reference.NativeUVInputC3SingleShellResidualWinding
import TiltedIsing.Impl.RG.TorusFirstStepImageForest

/-! # A bound independent of the offsets and of the growing torus side -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A bounded tested unfolded history has an absolute translation cap
from the selected-line mass and the common residual Gram bound. -/
theorem nativeUVC3MixedHistory_integral_norm_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 1 ≤ L)
    (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B₀ : ℝ) (hB₀ : ∀ u, ‖F u‖ ≤ B₀)
    (out : (Fin n ⊕ Fin 0) → ℝ × ℝ),
    let I := {i : Fin (b+1) // i ≠ root}
    let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ex z (a.blackVertex i)
    let B z i := y i + ex z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + ex z (own i)
    let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    let cap : ℝ := (2700 * (2 : ℝ)^(h+1))^(q-H.1.val.toList.length)
    ‖∫ z, nativeUVC3TestedMixedHistory a H.1.val H.2.val L j F (O z) (P z) (R z)‖ ≤
      B₀ * cap * (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^H.1.val.toList.length := by
  classical
  obtain ⟨κ₀, C, hκ, hC, HC⟩ := nativeUVC3PlanarHistoryLines_weightedMass
  refine ⟨C, hC, ?_⟩
  intro b q n a H L _ hL hside M h hM root χ ψ x y j F hF B₀ hB₀ out I ex A B own O R P cap
  let S := H.1.val
  let hist := H.2.val
  let ib := jetKernelOneStepHistoryBlackEmbedding hist
  let iw := jetKernelOneStepHistoryWhiteEmbedding hist
  let W (i l : Fin q) (v : ℝ × ℝ) :=
    if χ i = ψ l then ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 v 0 *
      ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) (χ i)) (-v)‖) else 0
  let J (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex D t hist).det
  obtain ⟨_, _, _, _, HR⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  have hcap (z : I → ℝ × ℝ) : ‖J (R z)‖ ≤ cap := by
    have he : R z = nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ (A z) (B z) := by
      unfold R
      rw [nativeUVC3ShellOccurrenceCovariance_eq_pullback, nativeUVC3OccurrenceCovarianceOn_eq_pullback,
        show ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) by omega]
    rw [he]
    exact (HR L hL hside h M hM S a.blackVertex a.whiteVertex H.1.property hist χ ψ (A z) (B z)).1
  have hB : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  have hsign (z : I → ℝ × ℝ) : ‖referenceUV_liftSign (referenceUV_wrapImages L j (O z))‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_wrapImages L j (O z)))
  have hL₁ (z : I → ℝ × ℝ) : ‖contractionCovarianceProduct (P z) hist‖ₑ ≤
      ∏ k : Fin S.toList.length, W (ib k) (iw k) (A z (ib k) - B z (iw k)) := by
    rw [← ofReal_norm, torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    refine Finset.prod_le_prod fun k _ => ?_
    change ENNReal.ofReal ‖P z (ib k) (iw k)‖ ≤ W (ib k) (iw k) (A z (ib k) - B z (iw k))
    unfold W
    simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · rw [norm_neg]
      apply ENNReal.ofReal_le_ofReal
      have hn : 0 ≤ dist (A z (ib k) - B z (iw k)) (0 : ℝ × ℝ) := dist_nonneg
      have hw : 1 ≤ referenceUV_steinerEdgeWeight 0 (A z (ib k) - B z (iw k)) (0 : ℝ × ℝ) := by
        unfold referenceUV_steinerEdgeWeight
        simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
        exact one_le_pow₀ (le_add_of_nonneg_right hn)
      exact le_mul_of_one_le_left (norm_nonneg _) hw
    · simp
  let value z := nativeUVC3TestedMixedHistory a S hist L j F (O z) (P z) (R z)
  have hpoint (z : I → ℝ × ℝ) : ‖value z‖ₑ ≤ ENNReal.ofReal (B₀*cap) *
      ∏ k : Fin S.toList.length, W (ib k) (iw k) (A z (ib k) - B z (iw k)) := by
    have hB' : ENNReal.ofReal (‖F (referenceUV_wrapReanchor L j (O z))‖ * ‖J (R z)‖) ≤
        ENNReal.ofReal (B₀*cap) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul (hB₀ _) (hcap z) (norm_nonneg _) hB)
    unfold value nativeUVC3TestedMixedHistory
    rw [← ofReal_norm, norm_mul, norm_mul, hsign z, one_mul, norm_mul]
    change ENNReal.ofReal (‖F (referenceUV_wrapReanchor L j (O z))‖ *
      (‖contractionCovarianceProduct (P z) hist‖ * ‖J (R z)‖)) ≤ _
    rw [← mul_assoc, mul_right_comm (‖F (referenceUV_wrapReanchor L j (O z))‖),
      ENNReal.ofReal_mul (by positivity), ofReal_norm]
    exact mul_le_mul' hB' (hL₁ z)
  have hmeas : Measurable (fun z : I → ℝ × ℝ =>
      ∏ k : Fin S.toList.length, W (ib k) (iw k) (A z (ib k) - B z (iw k))) := by
    have he (i : Fin (b+1)) : Measurable (fun z : I → ℝ × ℝ => ex z i) := by
      unfold ex
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    apply Finset.measurable_prod
    intro k _
    have hm : Measurable (W (ib k) (iw k)) := by
      unfold W
      split
      · have hcont : Continuous (fun z : ℝ × ℝ => referenceUV_steinerEdgeWeight 0 z 0) := by
          unfold referenceUV_steinerEdgeWeight
          fun_prop
        exact (hcont.mul (nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) _).1.norm).measurable.ennreal_ofReal
      · exact measurable_const
    exact hm.comp ((measurable_const.add (he _)).sub (measurable_const.add (he _)))
  have hmass := HC a H h root χ ψ x y 0 hκ.le
  change (∫⁻ z : I → ℝ × ℝ,
      ∏ k : Fin S.toList.length, W (ib k) (iw k) (A z (ib k) - B z (iw k))) ≤
    ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length at hmass
  have hh := (enorm_integral_le_lintegral_enorm (μ := volume) value).trans (lintegral_mono hpoint)
  rw [lintegral_const_mul _ hmeas] at hh
  have hh' := hh.trans (mul_le_mul' le_rfl hmass)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hh'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by rwa [ofReal_norm])

end TiltedIsing.Impl.Reference
