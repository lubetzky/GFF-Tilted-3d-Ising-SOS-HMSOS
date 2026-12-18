-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Chart-independent norm reserves through the second physical shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem physicalT2_normAt_le_initialMomentNorm {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    V.normAt κ ρ s ≤ V.initialMomentNorm κ ρ s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply (V.degreeNorm_le_initialMomentMass κ s hs n).trans
  apply mul_le_mul_left
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (show n + 1 ≤ n + 2 by omega)

/-- The corrected ordinary endpoint controls both representatives of
the first slow input. The indexed sampler makes the constants independent of the adapted chart. -/
theorem physicalT2_initialInputs_uniform :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ C > 0, ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (g : SourceRGNormalizedShells)
        (H : JetKernelPrescribedHistory) (x : ℝ), 0 ≤ x →
        let s := infraredScale D.shell 0
        H.localCoefficients 0 = V.localReadout s →
        V.normAt (2*κ) (2*ρ) s ≤ ENNReal.ofReal x →
        V.normAt κ ρ s ≤ ENNReal.ofReal (C*x) ∧
        (sourceRGSampledSourceFreeInput D g H V 0).normAt κ ρ s ≤ ENNReal.ofReal (C*x)
    := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS,κ₀,hcS,hκ₀,htrim⟩ := JetKernel.trim_initialMomentNorm_le
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκsmall ρ hρ
  obtain ⟨M,hM,hMoment⟩ := physicalT2_initialMomentNorm_le_reserve κ hκ
  obtain ⟨L,hL,hRead⟩ := jetLocalReadout_norm_bound κ hκ
  let B := (6*ρ^2+ρ^4) * (L*ρ⁻¹^2)
  let C := (1 + 3*cS + B)*M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm : M ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_left hM.le (by linarith)
  refine ⟨C,hM.trans_le hm,?_⟩
  intro D V g H x hx s hloc hV
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hmoment : V.initialMomentNorm κ ρ s ≤ ENNReal.ofReal (M*x) := by
    rw [ENNReal.ofReal_mul hM.le]
    exact (hMoment V ρ s (zero_le_one.trans hρ) hs).trans (mul_le_mul_right hV _)
  have hn := (physicalT2_normAt_le_initialMomentNorm V κ ρ s hs.le).trans hmoment
  refine ⟨hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hx)),?_⟩
  let J := JetKernel.localize D.shell.p s (V.localReadout s)
  let R := @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0
  have hR : R.normAt κ ρ s ≤ ENNReal.ofReal ((3*cS)*(M*x)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*cS)]
    rw [show R = _ from (coefficientRgReferenceSampler_trim D V 0).symm]
    exact (htrim κ hκ.le hκsmall D.shell 0 (coefficientRgReferenceSampler_valid D 0) ρ D.shell.p V).trans
      (mul_le_mul_right hmoment _)
  have hJ : J.normAt κ ρ s ≤ ENNReal.ofReal (B*(M*x)) := by
    have hb := hRead D.shell.p V ρ s hρ hs (hn.trans_lt ENNReal.ofReal_lt_top)
    calc
      _ ≤ ENNReal.ofReal (6*ρ^2+ρ^4) * ENNReal.ofReal ((V.localReadout s).magnitude : ℝ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact JetKernel.localize_normAt_le _ κ ρ s hs _
      _ ≤ ENNReal.ofReal (6*ρ^2+ρ^4) * (ENNReal.ofReal (L*ρ⁻¹^2)*ENNReal.ofReal (M*x)) :=
        mul_le_mul_right (hb.trans (mul_le_mul_right hn _)) _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB]
  have hi := sourceRGSampledSourceFreeInput_eq_add_trim D g H V 0
  dsimp only at hi
  rw [hloc] at hi
  change sourceRGSampledSourceFreeInput D g H V 0 = J.add R at hi
  rw [hi]
  calc
    _ ≤ _ := J.add_normAt_le R κ ρ s hs.le
    _ ≤ ENNReal.ofReal (B * (M*x)) + ENNReal.ofReal ((3*cS)*(M*x)) := add_le_add hJ hR
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      nlinarith only [mul_nonneg hM.le hx]

/-- The strong initial reserve pays for two actual shell contractions and the
first positive trim. The history guards are the generated ratio and
residual local caps on the prescribed prefix. -/
theorem physicalT2_twoActions_of_smallHistory
    {c₁ cΓ : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 1 ≤ ρ →
      4 * (Real.sqrt cΓ / ρ) ≤ 0.18 →
      ∃ δ > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p),
        let D := physicalNativeShellChart A
        let H := PhysicalT2BulkHistory.prescription A V
        let g := PhysicalT2BulkHistory.shells A V
        let θ := Real.sqrt 2 * κ
        V.normAt (2 * θ) (2 * ρ) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
        SourceRGShellBounds D 0 θ c₁ cΓ (g 0) →
        SourceRGShellBounds D 1 κ c₁ cΓ (g 1) →
        (∀ j < 2, ‖H.normalization j - 1‖ ≤ 1/96) →
        ((H.localCoefficients 1).magnitude : ℝ) ≤ δ →
        ∀ j ≤ 2,
          Quotient.mk (sourceRGActionSetoid D j) (PhysicalT2BulkHistory.normalized A V j) =
            coefficientRgSampledIntegratedAction D g H V j
    := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κI, hκI, hInitial⟩ := physicalT2_initialInputs_uniform
  obtain ⟨S, κT, hS, hκT, hTrim⟩ := JetKernel.trim_normAt_le
  have htwo : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have ht : 0 < Real.sqrt 2 := zero_lt_one.trans_le htwo
  refine ⟨min (κI / Real.sqrt 2) κT, lt_min (div_pos hκI ht) hκT, ?_⟩
  intro κ hκ hκ₀ ρ hρ hGram
  let θ := Real.sqrt 2 * κ
  have hθ : 0 < θ := mul_pos ht hκ
  have hκθ : κ ≤ θ := le_mul_of_one_le_left hκ.le htwo
  have hθI : θ ≤ κI := by
    change Real.sqrt 2 * κ ≤ κI
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp (hκ₀.trans (min_le_left _ _))
  obtain ⟨C, hC, hIn⟩ := hInitial θ hθ hθI ρ hρ
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := hTrim κ hκ (hκ₀.trans (min_le_right _ _))
  let E := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hE : 0 < E := by dsimp [E]; positivity
  let M := 6 * S * max M₁ M₂
  have hM : 0 < M := by
    have hm : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
    dsimp only [M]
    positivity
  let L := 6 * ρ^2 + ρ^4
  have hL : 0 < L := by dsimp [L]; positivity
  let B := L + M * (E * C)
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min (cΓ / (c₁ * C)) (cΓ / (c₁ * B))
  have hδ : 0 < δ := lt_min (div_pos hcΓ (mul_pos hc₁ hC))
    (div_pos hcΓ (mul_pos hc₁ hB))
  have hSmall (Y : ℝ) (hY : 0 < Y) (hy : δ ≤ cΓ / (c₁ * Y)) :
      (c₁ / cΓ) * (Y * δ) ≤ 1 := by
    calc
      _ ≤ (c₁ / cΓ) * (Y * (cΓ / (c₁ * Y))) := by gcongr
      _ = 1 := by field_simp
  have hCδ := hSmall C hC (min_le_left _ _)
  have hBδ := hSmall B hB (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro A V D H g t hV hS₀ hS₁ hζ hlocal
  let K := PhysicalT2BulkHistory.input A V
  let K' := sourceRGSampledSourceFreeInput D g H V
  let N := PhysicalT2BulkHistory.normalized A V
  let N' := coefficientRgSampledIntegratedKernel D g H V
  let s := infraredScale D.shell
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1/96) :
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve ζ hz]
  have hReserveOne : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve 1 (by simp)
  have hShrink (j : ℕ) :
      SourceRGShellBounds D j θ c₁ cΓ (g j) → SourceRGShellBounds D j κ c₁ cΓ (g j) := by
    rintro ⟨⟨hSupp, ⟨Q⟩⟩, hSmooth⟩
    exact ⟨⟨hSupp, ⟨Q.shrinkSpatialExponent hκ.le hκθ⟩⟩, hSmooth⟩
  obtain ⟨hInitV, hInitS⟩ := hIn D V g H δ hδ.le rfl hV
  have hK₀ : K 0 = V := physicalT2_firstInput A V _
  have hN (j : ℕ) : N (j+1) = (sourceRGGaussianStep D g j (K j)).normalize
      (H.normalization j) :=
    congrArg (fun F : JetKernel D.shell.p => F.normalize (H.normalization j))
      (PhysicalT2BulkHistory.raw_eq A V j)
  have hN' (j : ℕ) : N' (j+1) = (sourceRGGaussianStep D g j (K' j)).normalize
      (H.normalization j) := coefficientRgSampledIntegratedKernel_succ D g H V j
  have hDom (j : ℕ) (hj : j < 2) (a x : ℝ) (hx : 0 ≤ x)
      (hSmall : (c₁/cΓ)*x ≤ 1) (S : SourceRGShellBounds D j a c₁ cΓ (g j))
      {W : JetKernel D.shell.p} (hW : W.normAt a ρ (s j) ≤ ENNReal.ofReal x) :
      ((sourceRGGaussianStep D g j W).normalize (H.normalization j)).normAt a ρ (s (j+1)) ≤
        ENNReal.ofReal (E*x) :=
    physicalT2_normalizedStep_norm_le D g j W _ hρ' S (hζ j hj)
      (hreserve _ (hζ j hj)) hx hSmall hW
  have hFirst : (N 1).normAt θ ρ (s 1) ≤ ENNReal.ofReal (E*(C*δ)) := by
    rw [hN 0, hK₀]
    exact hDom 0 (by decide) θ _ (by positivity) hCδ hS₀ hInitV
  have hFirst' : (N' 1).normAt θ ρ (s 1) ≤ ENNReal.ofReal (E*(C*δ)) := by
    rw [hN' 0]
    exact hDom 0 (by decide) θ _ (by positivity) hCδ hS₀ hInitS
  let J := JetKernel.localize D.shell.p (s 1) (H.localCoefficients 1)
  have hJ : J.normAt κ ρ (s 1) ≤ ENNReal.ofReal (L * δ) :=
    (JetKernel.localize_normAt_le _ _ _ _ (hs 1) _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlocal hL.le))
  have hPrepared (W : JetKernel D.shell.p)
      (hW : W.normAt θ ρ (s 1) ≤ ENNReal.ofReal (E*(C*δ))) :
      (J.add (@JetKernel.trim (jetF54SamplingKernel D) _ W D.shell 1)).normAt κ ρ (s 1) ≤
        ENNReal.ofReal (B*δ) := by
    have ht := htrim D.shell 0 (coefficientRgReferenceSampler_valid D 1) ρ D.shell.p W
    rw [coefficientRgReferenceSampler_trim D W 1, W.pretrimNorm_eq_normAt_sqrt_two,
      ← infraredScale_succ] at ht
    have hm := ht.trans (mul_le_mul_right hW (ENNReal.ofReal M))
    refine (J.add_normAt_le _ _ _ _ (hs 1).le).trans ((add_le_add hJ hm).trans ?_)
    rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (show L * δ + M * (E * (C * δ)) = B * δ by
      dsimp [B]; ring))
  have hSecondIn : (K 1).normAt κ ρ (s 1) ≤ ENNReal.ofReal (B*δ) := by
    rw [show K 1 = _ from PhysicalT2BulkHistory.input_succ A V 0]
    exact hPrepared (N 1) hFirst
  have hSecondIn' : (K' 1).normAt κ ρ (s 1) ≤ ENNReal.ofReal (B*δ) := by
    rw [show K' 1 = _ from sourceRGSampledSourceFreeInput_eq_add_trim D g H V 1]
    exact hPrepared (N' 1) hFirst'
  have hSecond : (N 2).normAt κ ρ (s 2) ≤ ENNReal.ofReal (E*(B*δ)) := by
    rw [hN 1]
    exact hDom 1 (by decide) κ _ (by positivity) hBδ hS₁ hSecondIn
  have hSecond' : (N' 2).normAt κ ρ (s 2) ≤ ENNReal.ofReal (E*(B*δ)) := by
    rw [hN' 1]
    exact hDom 1 (by decide) κ _ (by positivity) hBδ hS₁ hSecondIn'
  have hKeep (W : JetKernel D.shell.p) (j : ℕ) (x : ℝ)
      (hW : W.normAt θ ρ (s j) ≤ ENNReal.ofReal x) :
      W.normAt κ ρ (s j) ≤ ENNReal.ofReal x :=
    (W.normAt_le_of_spatialWeight_le (hs j).le hκθ).trans hW
  apply PhysicalT2BulkHistory.sampledAction_of_norms A V 2 hκ hρ' hReserveOne
  · intro j hj
    interval_cases j
    · exact hShrink 0 hS₀
    · exact hS₁
  · intro j hj
    interval_cases j
    · exact ⟨(hKeep V 0 _ hInitV).trans_lt ENNReal.ofReal_lt_top,
        (hKeep V 0 _ hInitV).trans_lt ENNReal.ofReal_lt_top⟩
    · exact ⟨(hKeep _ 1 _ hFirst).trans_lt ENNReal.ofReal_lt_top,
        (hKeep _ 1 _ hFirst').trans_lt ENNReal.ofReal_lt_top⟩
    · exact ⟨hSecond.trans_lt ENNReal.ofReal_lt_top, hSecond'.trans_lt ENNReal.ofReal_lt_top⟩
  · intro j hj
    interval_cases j
    · refine ⟨C*δ, by positivity, hCδ, ?_, hKeep _ 0 _ hInitS⟩
      rw [show PhysicalT2BulkHistory.input A V 0 = V from hK₀]
      exact hKeep V 0 _ hInitV
    · exact ⟨B*δ, by positivity, hBδ, hSecondIn, hSecondIn'⟩

end TiltedIsing.Impl.RG.Packet3
