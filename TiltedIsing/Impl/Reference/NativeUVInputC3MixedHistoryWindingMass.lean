-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryExpansion
import TiltedIsing.Impl.Reference.NativeUVInputC3ResidualWindingLength
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarHistoryLineMass
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWindingReserve
import TiltedIsing.Impl.RG.TorusFirstStepImageForest

/-! # Weighted winding error of the exactly unfolded native history -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The only difference after exact line unfolding is the residual
determinant. The weighted absolute integral gains a stretched exponential
uniformly in the cutoff, with an incoming Steiner reserve on every child. -/
theorem nativeUVC3MixedHistory_residualDifference_weightedMass :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧
    ∀ {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ (M h : ℕ), h+1 ≤ M → ∀ (root : Fin (b+1)) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
    (∀ k, a.owner k = (pick k).1) → (∀ i, 0 < f i + g i) →
    ∀ (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (κ : ℝ), 0 ≤ κ → κ ≤ δ →
    ∀ (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight L κ x) →
      let S := H.1.val
      let hist := H.2.val
      let I := {i : Fin (b+1) // i ≠ root}
      let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
      let pos (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
      let p z k := pos k + ex z (a.owner k)
      let x z (i : Fin q) := p z (Fin.castAdd n (Fin.castAdd q i))
      let y z (i : Fin q) := p z (Fin.castAdd n (Fin.natAdd q i))
      let o z : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p z (Fin.natAdd (q+q) i)) Fin.elim0
      let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (x z) (y z)
      let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (x z) (y z)
      (∫⁻ z : I → ℝ × ℝ, ‖nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (P z) -
            nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (R z)‖ₑ) ≤
        ENNReal.ofReal (K*B * (10800 * (2 : ℝ)^(h+1))^(q-S.toList.length) * Real.exp (-c*√(L/4))) *
        (∏ i, ENNReal.ofReal (referenceUV_steinerWeight (κ+c/2) (Finset.univ.image (v i)))) *
        ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length := by
  classical
  obtain ⟨κ₀, C, hκ₀, hC, HC⟩ := nativeUVC3PlanarHistoryLines_weightedMass
  obtain ⟨B, c, hB, hc, hc₀, HB⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le_length κ₀ hκ₀
  refine ⟨κ₀/2, B, C, c, half_pos hκ₀, hB, hC, hc, ?_⟩
  intro b q n a H L _ hL hside M h hM root χ ψ f g pick howner hf v κ hκ hκδ j F K hK hF
    S hist I ex pos p x y o R P
  let ib := jetKernelOneStepHistoryBlackEmbedding hist
  let iw := jetKernelOneStepHistoryWhiteEmbedding hist
  let d z (l : Fin S.toList.length) := x z (ib l) - y z (iw l)
  let blocks z (i : Fin (b+1)) := √(Metric.diam (Set.range (fun k => p z ((a.words i).get k))))
  let len z := (∑ i, blocks z i) + ∑ l, √‖d z l‖
  let Ψ z := referenceUV_liftSign (referenceUV_wrapImages L j (o z)) * F (referenceUV_wrapReanchor L j (o z))
  let Γ := 10800 * (2 : ℝ)^(h+1)
  let J (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
    ∫ t in Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex D t hist).det
  let E := Real.exp (-c*√(L/4))
  let A := K*B * Γ^(q-S.toList.length) * E
  let W (i : Fin (b+1)) := referenceUV_steinerWeight (κ+c/2) (Finset.univ.image (v i))
  let line (i l : Fin q) (w : ℝ × ℝ) :=
    if χ i = ψ l then ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+c/2) w 0 *
      ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) (χ i)) (-w)‖) else 0
  let U (z : I → ℝ × ℝ) := ∏ l : Fin S.toList.length, line (ib l) (iw l) (d z l)
  have hpoint (z : I → ℝ × ℝ) :
      ‖nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (P z) -
          nativeUVC3TestedMixedHistory a S hist L j F (o z) (P z) (R z)‖ₑ ≤
        ENNReal.ofReal A * (∏ i, ENNReal.ofReal (W i)) * U z := by
    have hw := referencePlanar_historyTest_weight_absorb a H root f g pick howner v hf (ex z)
      L κ c hκ hc.le j F K hK hF
    change ‖Ψ z‖ * Real.exp (c*len z) ≤ (K * ∏ i, W i) *
      ∏ l, referenceUV_steinerEdgeWeight (κ+c/2) (d z l) 0 at hw
    have hr := HB L hL hside h M hM a H (p z) χ ψ
    have he : R z = nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ (x z) (y z) := by
      unfold R
      rw [nativeUVC3ShellOccurrenceCovariance_eq_pullback, nativeUVC3OccurrenceCovarianceOn_eq_pullback,
        show ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) by omega]
    have hr' : ‖J (P z) - J (R z)‖ ≤ Γ^(q-S.toList.length) * (B * E * Real.exp (c*len z)) := by
      rw [he]
      simpa only [d, len, blocks, ← dist_eq_norm] using hr
    let t := contractionCovarianceProduct (P z) hist
    let V := ∏ l : Fin S.toList.length, referenceUV_steinerEdgeWeight (κ+c/2) (d z l) (0 : ℝ × ℝ)
    have hV : 0 ≤ V := by unfold V referenceUV_steinerEdgeWeight; positivity
    have hline : U z = ENNReal.ofReal (V * ‖t‖) := by
      unfold U V t
      rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod, ← Finset.prod_mul_distrib,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)]
      refine Finset.prod_congr rfl fun l _ => ?_
      change line (ib l) (iw l) (d z l) =
        ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+c/2) (d z l) 0 * ‖P z (ib l) (iw l)‖)
      unfold line
      simp only [P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply, d]
      split_ifs <;> simp
    unfold nativeUVC3TestedMixedHistory
    change ‖Ψ z * (t * J (P z)) - Ψ z * (t * J (R z))‖ₑ ≤ _
    rw [← mul_sub, ← mul_sub, ← ofReal_norm, norm_mul (Ψ z), norm_mul t, hline,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold W referenceUV_steinerWeight; positivity),
      ← ENNReal.ofReal_mul (by unfold A; positivity), ← ENNReal.ofReal_mul (by unfold A W referenceUV_steinerWeight; positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖Ψ z‖ * (‖t‖ * (Γ^(q-S.toList.length) * (B * E * Real.exp (c*len z)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (norm_nonneg _)) (norm_nonneg _)
      _ = (‖Ψ z‖ * Real.exp (c*len z)) * (‖t‖ * Γ^(q-S.toList.length) * (B*E)) := by ring
      _ ≤ ((K * ∏ i, W i) * V) * (‖t‖ * Γ^(q-S.toList.length) * (B*E)) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by unfold A; ring
  have hm : Measurable U := by
    have he (i : Fin (b+1)) : Measurable (fun z : I → ℝ × ℝ => ex z i) := by
      unfold ex
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    unfold U
    apply Finset.measurable_prod
    intro l _
    have hl : Measurable (line (ib l) (iw l)) := by
      unfold line
      split
      · have hcont : Continuous (fun z : ℝ × ℝ => referenceUV_steinerEdgeWeight (κ+c/2) z 0) := by
          unfold referenceUV_steinerEdgeWeight
          fun_prop
        exact (hcont.mul (nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) _).1.norm).measurable.ennreal_ofReal
      · exact measurable_const
    exact hl.comp ((measurable_const.add (he _)).sub (measurable_const.add (he _)))
  have hmass : (∫⁻ z, U z) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length := by
    exact HC a H h root χ ψ (fun i => pos (Fin.castAdd n (Fin.castAdd q i)))
      (fun i => pos (Fin.castAdd n (Fin.natAdd q i))) (κ+c/2) (by linarith)
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul' le_rfl hmass

end TiltedIsing.Impl.Reference
