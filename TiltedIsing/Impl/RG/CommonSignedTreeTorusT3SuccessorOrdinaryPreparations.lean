-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2TwoShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # Ordinary preparations through shell two -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The native and sampled ordinary inputs are both controlled through the
second outgoing preparation. The endpoint spends a spatial reserve at
each of the two positive-depth trims. -/
theorem physicalT3_twoOrdinaryPreparations_of_smallHistory
    {c₁ cΓ : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κCap > (0 : ℝ), ∀ κ ρ : ℝ, 0 < κ → κ ≤ κCap → 1 ≤ ρ →
      4 * (Real.sqrt cΓ / ρ) ≤ 0.18 →
      ∃ δ > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p),
        let D := physicalNativeShellChart A
        let H := PhysicalT2BulkHistory.prescription A V
        let g := PhysicalT2BulkHistory.shells A V
        let s := infraredScale D.shell
        let weight (j : ℕ) := (Real.sqrt 2)^(2-j)*κ
        V.normAt (2*weight 0) (2*ρ) (s 0) ≤ ENNReal.ofReal δ →
        (∀ j < 2, SourceRGShellBounds D j (weight j) c₁ cΓ (g j)) →
        (∀ j < 2, ‖H.normalization j - 1‖ ≤ 1/96) →
        (∀ j, 0 < j → j ≤ 2 → ((H.localCoefficients j).magnitude : ℝ) ≤ δ) →
        ∀ j ≤ 2,
          (PhysicalT2BulkHistory.normalized A V j).FiniteAt κ ρ (s j) ∧
          (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ (s j) ∧
          ∃ x > 0, 2*(c₁/cΓ)*x < 1 ∧
            (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) < ENNReal.ofReal x ∧
            (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal x
    := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κI, hκI, hInitial⟩ := physicalT2_initialInputs_uniform
  obtain ⟨S, κT, hS, hκT, hTrim⟩ := JetKernel.trim_normAt_le
  have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  refine ⟨min κI κT / 2, div_pos (lt_min hκI hκT) (by norm_num), ?_⟩
  intro κ ρ hκ hκCap hρ hGram
  let w (j : ℕ) : ℝ := (Real.sqrt 2)^(2-j)*κ
  have hWeight (j : ℕ) : κ ≤ w j := by
    unfold w
    exact le_mul_of_one_le_left hκ.le (one_le_pow₀ hsqrt)
  have hWeightPos (j : ℕ) : 0 < w j := hκ.trans_le (hWeight j)
  have hFactor (j : ℕ) (hj : j < 2) : Real.sqrt 2 * w (j+1) = w j := by
    interval_cases j
    · simp [w, ← mul_assoc, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    · simp [w]
  have hWeight₀ : w 0 = 2*κ := by
    change Real.sqrt 2 ^ 2 * κ = 2 * κ
    rw [Real.sq_sqrt (by norm_num)]
  have hCap₀ : w 0 ≤ min κI κT := by
    rw [hWeight₀, mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hκCap
  have hCap (j : ℕ) (hj : j ≤ 2) : w j ≤ min κI κT := by
    apply le_trans _ hCap₀
    unfold w
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsqrt (Nat.sub_le _ _)) hκ.le
  obtain ⟨C, hC, hInit⟩ :=
    hInitial (w 0) (hWeightPos 0) (hCap₀.trans (min_le_left _ _)) ρ hρ
  let E := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hE : 0 < E := by unfold E; positivity
  let L := 6 * ρ^2 + ρ^4
  have hL : 0 < L := by unfold L; positivity
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1/96) :
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve ζ hz]
  have trim (j : ℕ) (hj : j < 2) :
      ∃ M > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData) (W : JetKernel D.shell.p),
        (@JetKernel.trim (jetF54SamplingKernel D) _ W D.shell (j+1)).normAt
          (w (j+1)) ρ (infraredScale D.shell (j+1)) ≤
          ENNReal.ofReal M * W.normAt (w j) ρ (infraredScale D.shell (j+1)) := by
    obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ :=
      hTrim (w (j+1)) (hWeightPos _) ((hCap _ (by omega)).trans (min_le_right _ _))
    have hM : 0 < 6 * S * max M₁ M₂ :=
      mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hS))
        (zero_lt_one.trans_le (hM₁.trans (le_max_left _ _)))
    refine ⟨_, hM, ?_⟩
    intro D W
    have h := htrim D.shell j (coefficientRgReferenceSampler_valid D (j+1)) ρ D.shell.p W
    rwa [coefficientRgReferenceSampler_trim D W (j+1),
      W.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ, hFactor j hj] at h
  obtain ⟨M₁, hM₁, hTrim₁⟩ := trim 0 (by decide)
  obtain ⟨M₂, hM₂, hTrim₂⟩ := trim 1 (by decide)
  let B := L + M₁*(E*C)
  let B' := L + M₂*(E*B)
  have hB : 0 < B := by unfold B; positivity
  have hB' : 0 < B' := by unfold B'; positivity
  let P := max C (max B B')
  have hP : 0 < P := hC.trans_le (le_max_left _ _)
  let x := cΓ/(4*c₁)
  have hx : 0 < x := by unfold x; positivity
  let δ := x/(2*P)
  have hδ : 0 < δ := by unfold δ; positivity
  have hSmall : 2*(c₁/cΓ)*x < 1 := by unfold x; field_simp; nlinarith
  have hBound (p : ℝ) (hp : p ≤ P) : p*δ < x := by
    calc
      _ ≤ P*δ := mul_le_mul_of_nonneg_right hp hδ.le
      _ = x/2 := by unfold δ; field_simp
      _ < x := by linarith
  have hCδ := hBound C (le_max_left _ _)
  have hBδ := hBound B ((le_max_left _ _).trans (le_max_right _ _))
  have hB'δ := hBound B' ((le_max_right _ _).trans (le_max_right _ _))
  have hConv (y : ℝ) (hy : y < x) : (c₁/cΓ)*y ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hy.le (div_nonneg hc₁.le hcΓ.le)
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro A V D H g s weight hV hShell hζ hLocal
  let K := PhysicalT2BulkHistory.input A V
  let K' := sourceRGSampledSourceFreeInput D g H V
  let N := PhysicalT2BulkHistory.normalized A V
  let N' := coefficientRgSampledIntegratedKernel D g H V
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hN (j : ℕ) : N (j+1) =
      (sourceRGGaussianStep D g j (K j)).normalize (H.normalization j) :=
    congrArg (fun F : JetKernel D.shell.p => F.normalize (H.normalization j))
      (PhysicalT2BulkHistory.raw_eq A V j)
  have hN' (j : ℕ) : N' (j+1) =
      (sourceRGGaussianStep D g j (K' j)).normalize (H.normalization j) :=
    coefficientRgSampledIntegratedKernel_succ D g H V j
  have hK (j : ℕ) : K (j+1) =
      (JetKernel.localize D.shell.p (s (j+1)) (H.localCoefficients (j+1))).add
        (@JetKernel.trim (jetF54SamplingKernel D) _ (N (j+1)) D.shell (j+1)) :=
    PhysicalT2BulkHistory.input_succ A V j
  have hK' (j : ℕ) : K' (j+1) =
      (JetKernel.localize D.shell.p (s (j+1)) (H.localCoefficients (j+1))).add
        (@JetKernel.trim (jetF54SamplingKernel D) _ (N' (j+1)) D.shell (j+1)) :=
    sourceRGSampledSourceFreeInput_eq_add_trim D g H V (j+1)
  have prepare (j : ℕ) (hj : j < 2) (M : ℝ) (hM : 0 < M)
      (hTrimJ : ∀ W : JetKernel D.shell.p,
        (@JetKernel.trim (jetF54SamplingKernel D) _ W D.shell (j+1)).normAt
          (w (j+1)) ρ (s (j+1)) ≤ ENNReal.ofReal M * W.normAt (w j) ρ (s (j+1)))
      (y : ℝ) (hy : 0 ≤ y) (hyx : y < x)
      (hI : (K j).normAt (w j) ρ (s j) ≤ ENNReal.ofReal y)
      (hI' : (K' j).normAt (w j) ρ (s j) ≤ ENNReal.ofReal y) :
      (N (j+1)).normAt (w j) ρ (s (j+1)) ≤ ENNReal.ofReal (E*y) ∧
      (N' (j+1)).normAt (w j) ρ (s (j+1)) ≤ ENNReal.ofReal (E*y) ∧
      (K (j+1)).normAt (w (j+1)) ρ (s (j+1)) ≤ ENNReal.ofReal (L*δ+M*(E*y)) ∧
      (K' (j+1)).normAt (w (j+1)) ρ (s (j+1)) ≤ ENNReal.ofReal (L*δ+M*(E*y)) := by
    have contract (W : JetKernel D.shell.p) (hW : W.normAt (w j) ρ (s j) ≤ ENNReal.ofReal y) :=
      physicalT2_normalizedStep_norm_le D g j W _ hρ' (hShell j hj) (hζ j hj)
        (hreserve _ (hζ j hj)) hy (hConv y hyx) hW
    have hOut : (N (j+1)).normAt (w j) ρ (s (j+1)) ≤ ENNReal.ofReal (E*y) :=
      hN j ▸ contract _ hI
    have hOut' : (N' (j+1)).normAt (w j) ρ (s (j+1)) ≤ ENNReal.ofReal (E*y) :=
      hN' j ▸ contract _ hI'
    let J := JetKernel.localize D.shell.p (s (j+1)) (H.localCoefficients (j+1))
    have hJ : J.normAt (w (j+1)) ρ (s (j+1)) ≤ ENNReal.ofReal (L * δ) :=
      (JetKernel.localize_normAt_le _ _ _ _ (hs _) _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal _ (by omega) (by omega)) hL.le))
    have next (W : JetKernel D.shell.p)
        (hW : W.normAt (w j) ρ (s (j+1)) ≤ ENNReal.ofReal (E*y)) :
        (J.add (@JetKernel.trim (jetF54SamplingKernel D) _ W D.shell (j+1))).normAt
          (w (j+1)) ρ (s (j+1)) ≤ ENNReal.ofReal (L*δ+M*(E*y)) := by
      refine (J.add_normAt_le _ _ _ _ (hs _).le).trans ((add_le_add hJ
        ((hTrimJ W).trans (mul_le_mul_right hW _))).trans ?_)
      rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ⟨hOut, hOut', hK j ▸ next _ hOut, hK' j ▸ next _ hOut'⟩
  have hK₀ : K 0 = V := physicalT2_firstInput A V _
  obtain ⟨hIn₀, hIn₀'⟩ := hInit D V g H δ hδ.le rfl hV
  obtain ⟨hN₁,hN₁',hI₁,hI₁'⟩ :=
    prepare 0 (by decide) M₁ hM₁ (hTrim₁ D) _ (by positivity) hCδ (hK₀ ▸ hIn₀) hIn₀'
  have hB_eq : L*δ+M₁*(E*(C*δ)) = B*δ := by unfold B; ring
  rw [hB_eq] at hI₁ hI₁'
  obtain ⟨hN₂,hN₂',hI₂,hI₂'⟩ :=
    prepare 1 (by decide) M₂ hM₂ (hTrim₂ D) _ (by positivity) hBδ hI₁ hI₁'
  have hB'_eq : L*δ+M₂*(E*(B*δ)) = B'*δ := by unfold B'; ring
  rw [hB'_eq] at hI₂ hI₂'
  have keep (U : JetKernel D.shell.p) (j k : ℕ) (b : ℝ)
      (h : U.normAt (w k) ρ (s j) ≤ ENNReal.ofReal b) :
      U.normAt κ ρ (s j) ≤ ENNReal.ofReal b :=
    (U.normAt_le_of_spatialWeight_le (hs j).le (hWeight k)).trans h
  have assemble (j : ℕ) (a b d : ℝ) (hd : d < x)
      (hn : (N j).normAt κ ρ (s j) ≤ ENNReal.ofReal a)
      (hn' : (N' j).normAt κ ρ (s j) ≤ ENNReal.ofReal b)
      (hi : (K j).normAt κ ρ (s j) ≤ ENNReal.ofReal d)
      (hi' : (K' j).normAt κ ρ (s j) ≤ ENNReal.ofReal d) :
      (N j).FiniteAt κ ρ (s j) ∧ (N' j).FiniteAt κ ρ (s j) ∧
        ∃ z > 0, 2*(c₁/cΓ)*z < 1 ∧
          (K j).normAt κ ρ (s j) < ENNReal.ofReal z ∧
          (K' j).normAt κ ρ (s j) ≤ ENNReal.ofReal z :=
    ⟨hn.trans_lt ENNReal.ofReal_lt_top, hn'.trans_lt ENNReal.ofReal_lt_top, x, hx, hSmall,
      hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hx).2 hd),
      hi'.trans (ENNReal.ofReal_le_ofReal hd.le)⟩
  intro j hj
  interval_cases j
  · have h := keep V 0 0 _ hIn₀
    exact assemble 0 _ _ _ hCδ h h (hK₀ ▸ h) (keep _ 0 0 _ hIn₀')
  · exact assemble 1 _ _ _ hBδ (keep _ 1 0 _ hN₁) (keep _ 1 0 _ hN₁')
      (keep _ 1 1 _ hI₁) (keep _ 1 1 _ hI₁')
  · exact assemble 2 _ _ _ hB'δ (keep _ 2 1 _ hN₂) (keep _ 2 1 _ hN₂')
      (keep _ 2 2 _ hI₂) (keep _ 2 2 _ hI₂')

/-- A raw local readout and the causal reference ratio bound the
prescribed local coefficients after their single field conversion. -/
theorem physicalT3_prescribedLocals_succ_le (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (j : ℕ) {x y M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M)
    (hUnit : ∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ M)
    (hRaw : ‖jetFlowLocalEncode ((PhysicalT2BulkHistory.raw A V j).localReadout
      (infraredScale A.shell (j+1)))‖ ≤ x)
    (hRatio : ‖KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1‖ ≤ y)
    (hDiv : 1/2 ≤ ‖PhysicalT2BulkHistory.divisor A V j‖) :
    ((PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1)).magnitude ≤
      (4*(x+y*M) : ℝ)
    := by
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  let z := KernelChart.z (u (j+1)).1
  let B := PhysicalT2BulkHistory.raw A V j
  let v := B.localReadout (infraredScale A.shell (j+1))
  let f := jetFlowLocalEncode v
  have hGen : z = physicalT2ReferenceScalar A j (quarticPrefix (u j).1) (ratioPrefix (u j).1) :=
    KernelChart.referenceAdvance_ratio C _ (u j)
  have hu : (u (j+1)).1 = Fin.snoc (u j).1 (C.readAtRatio (j := j) B z, z) := by
    rw [hGen]
    rfl
  have hLoc : (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
      ⟨fun w => v.nu w / (1+z),
       fun w a => (v.slope w a - z * C.unitJet w a) / (1+z), v.quartic / (1+z)^2⟩ := by
    change (⟨fun w => ((u (j+1)).1 (Fin.last (j+1))).1.1 w / (1+z),
      fun w a => ((u (j+1)).1 (Fin.last (j+1))).1.2.1 w a / (1+z),
      ((u (j+1)).1 (Fin.last (j+1))).1.2.2⟩ : JetLocalCoefficients) = _
    rw [hu, Fin.snoc_last]
    rfl
  have hDen : 1/2 ≤ ‖1 + z‖ := hDiv
  have hDenSq : 1/4 ≤ ‖1 + z‖^2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2 : ℝ)) hDen 2
    norm_num at h
    exact h
  have hPos : 0 < ‖1+z‖ := (by norm_num : 0 < (1/2 : ℝ)).trans_le hDen
  have hBound : 0 ≤ 4*(x+y*M) := by positivity
  have hPaid : x+y*M ≤ 4*(x+y*M) * ‖1+z‖ := by
    have h := mul_le_mul_of_nonneg_left hDen hBound
    nlinarith only [h, show 0 ≤ x+y*M by positivity]
  rw [hLoc]
  apply JetLocalCoefficients.magnitude_le_of_coefficients_le _ _ hBound
  · intro w
    change ‖v.nu w / (1+z)‖ ≤ _
    rw [norm_div]
    have h := (norm_le_pi_norm f.1 w).trans ((norm_fst_le f).trans hRaw)
    change ‖v.nu w‖ ≤ x at h
    exact (div_le_iff₀ hPos).2 (h.trans ((le_add_of_nonneg_right (mul_nonneg hy hM)).trans hPaid))
  · intro w a
    change ‖(v.slope w a - z * C.unitJet w a) / (1+z)‖ ≤ _
    rw [norm_div]
    have h := (norm_le_pi_norm (f.2.1 w) a).trans ((norm_le_pi_norm f.2.1 w).trans
      ((norm_fst_le f.2).trans ((norm_snd_le f).trans hRaw)))
    change ‖v.slope w a‖ ≤ x at h
    have hK : ‖z * C.unitJet w a‖ ≤ y*M := by
      rw [norm_mul]
      exact mul_le_mul hRatio (hUnit w a) (norm_nonneg _) hy
    exact (div_le_iff₀ hPos).2 ((norm_sub_le _ _).trans ((add_le_add h hK).trans hPaid))
  · change ‖v.quartic / (1+z)^2‖ ≤ _
    rw [norm_div, norm_pow]
    have h := (norm_snd_le f.2).trans ((norm_snd_le f).trans hRaw)
    change ‖v.quartic‖ ≤ x at h
    have hh := mul_le_mul_of_nonneg_left hDenSq hBound
    apply (div_le_iff₀ (pow_pos hPos 2)).2
    nlinarith only [h, hh, mul_nonneg hy hM]

end TiltedIsing.Impl.RG.Packet3
