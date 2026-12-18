-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgSampledWickStepContinuity
public import TiltedIsing.Impl.RG.CoefficientRgSampledTrimContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryStepBudget
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Joint finite-prefix readouts on the actual sampled recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem sampledLocalize_coefficient_continuous
    {X : Type*} [TopologicalSpace X] (p : X → Fin 2 → ℝ × ℝ) (s : X → ℝ)
    (a : X → JetLocalCoefficients) (hs : Continuous s)
    (hν : ∀ w, Continuous fun t => (a t).nu w)
    (hv : ∀ w i, Continuous fun t => (a t).slope w i)
    (hQuartic : Continuous fun t => (a t).quartic)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun t => (JetKernel.localize (p t) (s t) (a t)).value n l z := by
  have hOnsite (d : ℕ) (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
      (hb : InfraredBalancedLabels fun i => (b i).1) (hm : ∀ t, jetWordMomentum (p t) b = 0)
      (c : X → ℂ) (hc : Continuous c) :
      Continuous fun t => (JetKernel.onsite (p t) d hd he b hb (hm t) (c t)).value n l z := by
    unfold JetKernel.onsite
    dsimp only
    split_ifs <;> first | exact hc.mul_const _ | exact continuous_const
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum]
  apply Continuous.add
  · apply Continuous.add
    · apply continuous_finsetSum
      intro w _
      exact hOnsite 2 (by decide) (by decide) (jetQuadraticWord w JetMultiIndex.zero)
        (jetQuadraticWord_balanced _ _) (fun t => jetQuadraticWord_momentum (p t) _ _) _
        ((Complex.continuous_ofReal.comp hs).mul (hν w))
    · apply continuous_finsetSum
      intro wi _
      exact hOnsite 2 (by decide) (by decide) (jetQuadraticWord wi.1 (JetMultiIndex.unit wi.2))
        (jetQuadraticWord_balanced _ _) (fun t => jetQuadraticWord_momentum (p t) _ _) _
        ((hv wi.1 wi.2).const_mul _)
  · exact hOnsite 4 (by decide) (by decide) jetQuarticWord jetQuarticWord_balanced
      (fun t => jetQuarticWord_momentum (p t)) _ hQuartic

/-- The actual coefficientwise recursion is jointly continuous at
each finite shell. The incoming degree reserve and the primitive
shell bounds also supply the outgoing norm budget. At each
successor the proof uses all signed canonical data, the
normalized carry, and the intervening trim (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledIntegratedKernel_continuous_of_prefixBounds
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [JetSamplingKernel]
    (D : X → AdaptedInfraredCutoffData) (g : X → SourceRGNormalizedShells)
    (H : X → JetKernelPrescribedHistory) (U : ∀ t, JetKernel (D t).shell.p)
    (s₀ : {s : ℝ // 0 < s}) (hScale : ∀ t, (D t).shell.dStar = s₀)
    (hInv : Continuous fun t => jetAdaptedMomentumInverse (D t))
    (hp : ∀ w, Continuous fun t => (D t).shell.p w)
    (hν : ∀ k w, Continuous fun t => ((H t).localCoefficients k).nu w)
    (hv : ∀ k w i, Continuous fun t => ((H t).localCoefficients k).slope w i)
    (hQuartic : ∀ k, Continuous fun t => ((H t).localCoefficients k).quartic)
    (hζ : ∀ k, Continuous fun t => (H t).normalization k)
    (hU : ∀ n l z, Continuous fun t => (U t).value n l z)
    {κ ρ c₁ cΓ ε : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hε : ε ≤ 1 / 96) (hGram : 4 * Real.sqrt cΓ / ρ ≤ 0.18)
    (hRatio : ∀ t k, ‖(H t).normalization k - 1‖ ≤ ε)
    (hPair : ∀ k l m, Continuous fun t => (sourceRGShellPairing (D t) (g t k)).value l m)
    (hShell : ∀ k t, Nonempty (JetKernelTreeShellControl (sourceRGShellPairing (D t) (g t k))
      κ (infraredScale (D t).shell k) c₁ cΓ))
    (hInitial : ∃ B : ℝ, ∀ t, (U t).normAt κ ρ s₀.val ≤ ENNReal.ofReal B)
    (hInput : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ (c₁ / cΓ) * B ≤ 1 ∧ ∀ t,
      (sourceRGSampledSourceFreeInput (D t) (g t) (H t) (U t) k).normAt
          κ (2 * ρ) (s₀.val / (2 : ℝ) ^ k) ≤ ENNReal.ofReal B)
    (j : ℕ) :
    (∀ n (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
      Continuous (fun t => (coefficientRgSampledIntegratedKernel (D t) (g t) (H t) (U t) j).value n l z)) ∧
    ∀ (r : X → ℝ), Continuous r → (∀ t, 0 < r t) →
      Continuous (fun t => jetFlowLocalEncode
        ((coefficientRgSampledIntegratedKernel (D t) (g t) (H t) (U t) j).localReadout (r t))) := by
  classical
  let F (k : ℕ) (t : X) := coefficientRgSampledIntegratedKernel (D t) (g t) (H t) (U t) k
  have hSc (k : ℕ) (t : X) : infraredScale (D t).shell k = s₀.val / (2 : ℝ) ^ k := by
    rw [infraredScale, hScale t]
  have hS₀ : Continuous (fun t => (D t).shell.dStar.val) := by
    simp only [hScale]; exact continuous_const
  have hSN (k : ℕ) : Continuous (fun t => infraredScale (D t).shell k) := by
    simp only [hSc]; exact continuous_const
  have hζne (k : ℕ) (t : X) : (H t).normalization k ≠ 0 := by
    intro he
    have h := (hRatio t k).trans hε
    norm_num [he] at h
  let V (k : ℕ) (t : X) := sourceRGSampledSourceFreeInput (D t) (g t) (H t) (U t) k
  choose B hB hSmall hN using hInput
  have hNL (k : ℕ) (t : X) :
      (V k t).normAt κ ρ (s₀.val / (2 : ℝ) ^ k) ≤ ENNReal.ofReal (B k) := by
    refine le_trans ?_ (hN k t)
    rw [JetKernel.normAt_eq_coefficientMass, JetKernel.normAt_eq_coefficientMass]
    apply ENNReal.tsum_le_tsum
    intro i
    unfold JetKernel.coefficientNormMass
    apply mul_le_mul' ?_ le_rfl
    apply mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le (by linarith) _)
      (Real.rpow_nonneg (div_nonneg s₀.property.le (pow_nonneg (by norm_num) _)) _)
  have hRpow (k : ℕ) (t : X) :
      (2 * ‖(H t).normalization k‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith only [jetSharp_normalization_reserve _ ((hRatio t k).trans hε), hGram,
      show 4 * (Real.sqrt cΓ / ρ) = 4 * Real.sqrt cΓ / ρ from by ring]
  have hOut (k : ℕ) : ∃ C : ℝ, ∀ t, (F k t).normAt κ ρ (s₀.val / (2 : ℝ) ^ k) ≤ ENNReal.ofReal C := by
    cases k with
    | zero => simpa [F, coefficientRgSampledIntegratedKernel] using hInitial
    | succ k =>
      refine ⟨(6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) * B k, fun t => ?_⟩
      rw [← hSc _ t]
      change (coefficientRgSampledIntegratedKernel (D t) (g t) (H t) (U t) (k + 1)).normAt _ _ _ ≤ _
      rw [coefficientRgSampledIntegratedKernel_succ]
      exact sourceRGGaussianStep_normalize_normAt_le_of_shellControl (D t) (g t) k
        hρ (hShell k t).some ((H t).normalization k) ((hRatio t k).trans hε) (hRpow k t)
        (V k t) (hB k) (hSmall k) (by simpa only [hSc] using hNL k t)
  have hCoefficients (k : ℕ) : ∀ n (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
      Continuous (fun t => (F k t).value n l z) := by
    induction k with
    | zero => exact hU
    | succ k ih =>
      intro n l z
      let s := s₀.val / (2 : ℝ) ^ k
      have hs : 0 < s := div_pos s₀.property (by positivity)
      obtain ⟨B₀, hB₀⟩ := hOut k
      have hVC (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
          Continuous fun t => (V k t).value n l z := by
        have hl := sampledLocalize_coefficient_continuous (fun t => (D t).shell.p)
          (fun t => infraredScale (D t).shell k) (fun t => (H t).localCoefficients k)
          (hSN k) (hν k) (hv k) (hQuartic k) n l z
        have ht := coefficientRgSampledTrim_continuous_of_normBound D (F k) k hS₀ hInv hp
          hκ hρ hs hB₀ ih n l z
        refine (hl.add ht).congr fun t => ?_
        cases k <;> rfl
      let S (t : X) : JetKernelTreeShellControl (sourceRGShellPairing (D t) (g t k)) κ s c₁ cΓ := by
        dsimp only [s]
        rw [← hSc k t]
        exact (hShell k t).some
      have hReserve (t : X) : 1 / Real.sqrt (2 * ‖(H t).normalization k‖) +
          4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
        have he := hRpow k t
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div] at he
        exact he
      have hStep := coefficientRgSampledWick_normalizedStep_continuous_of_normReserve
        (fun t => (D t).shell.p) (fun t => sourceRGShellPairing (D t) (g t k)) (V k)
        (fun t => (H t).normalization k) hκ hρ hs (a := 2) (by norm_num) hc₁ hcΓ (hB k) hε
        (fun t => hRatio t k) (hζne k) (hζ k) hReserve (hSmall k) (hNL k) (hN k) S hp (hPair k) hVC n l z
      refine hStep.congr fun t => ?_
      change _ = (coefficientRgSampledIntegratedKernel (D t) (g t) (H t) (U t) (k + 1)).value n l z
      rw [coefficientRgSampledIntegratedKernel_succ]
      rfl
  refine ⟨hCoefficients j, fun r hr hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hOut j
  exact coefficientRgSampledReadout_continuous_of_normBound (fun t => (D t).shell.p)
    (F j) r hr hr₀ hκ hρ (div_pos s₀.property (by positivity)) hC
    (fun n _ a v => hCoefficients j (n + 1) a v.val)

end TiltedIsing.Impl.RG
