-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledWickDegreeReserve
public import TiltedIsing.Impl.RG.CoefficientRgSampledWickDatumContinuity
import Mathlib.Tactic

/-! # Joint coefficient continuity of an actual normalized sampled step -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem sampledWick_colorDatum_pinned_continuous
    {X : Type*} [TopologicalSpace X] {r : ℕ}
    (p : X → Fin 2 → ℝ × ℝ) (g : ∀ t, JetKernelOneStepPairingData (p t))
    (V : ∀ t, JetKernel (p t)) (d : JetKernelOneStepColorDatum (r + 1))
    {κ ρ s c₁ cΓ B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : ∀ t, (V t).normAt κ ρ s ≤ ENNReal.ofReal B)
    (S : ∀ t, JetKernelTreeShellControl (g t) κ s c₁ cΓ)
    (hg : ∀ l m, Continuous fun t => (g t).value l m)
    (hCoeff : ∀ n l z, Continuous fun t => (V t).value n l z)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) (pin : Fin n) (hp : z pin = 0) :
    Continuous fun t => (JetKernel.oneStepColorContraction (g t) (r + 1) d (fun _ => V t)).value n l z := by
  by_cases h : n = d.external
  · subst n
    exact coefficientRgSampledWick_maskedDatum_continuous p g V d.family d.nonconstant
      (fun i => (d.length i).symm ▸ d.even i)
      (fun i => by rw [d.length]; omega) d.mask hκ hρ hs hV S hg hCoeff l z pin hp
  · dsimp only [JetKernelOneStepColorDatum.external] at h
    simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right h, continuous_const]

private theorem sampledWick_pointwise_character_continuous
    {X : Type*} [TopologicalSpace X]
    (p : X → Fin 2 → ℝ × ℝ) (hp : ∀ w, Continuous fun t => p t w)
    {n : ℕ} (a : Fin n → JetLeg) (z : ℤ × ℤ) :
    Continuous fun t => renormalizedLatticeCharacter (jetWordMomentum (p t) a) z := by
  have hm : Continuous fun t => jetWordMomentum (p t) a := by
    unfold jetWordMomentum
    exact continuous_finsetSum _ fun i _ => by
      unfold infraredSignedMomentum
      split_ifs <;> first | exact hp _ | exact (hp _).neg
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((by fun_prop [sourceMomentumDot] :
      Continuous (fun q => sourceMomentumDot q (rgIntegerDisplacement z))).comp hm)))

/-- The full normalized canonical step is coefficientwise continuous.
Each fixed input datum uses the absolute spatial envelope. The strict
degree reserve controls the remaining signed sum, including the
branching sum in the actual canonical integration. The carry has the
same normalization as the summed terms (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledWick_normalizedStep_continuous_of_normReserve
    {X : Type*} [TopologicalSpace X] [JetSamplingKernel]
    (p : X → Fin 2 → ℝ × ℝ) (g : ∀ t, JetKernelOneStepPairingData (p t))
    (V : ∀ t, JetKernel (p t)) (ζ : X → ℂ)
    {κ ρ s c₁ cΓ a ε B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ha : 1 < a) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hε : ε ≤ 1 / 96) (hζ : ∀ t, ‖ζ t - 1‖ ≤ ε)
    (hζnz : ∀ t, ζ t ≠ 0) (hζc : Continuous ζ)
    (hreserve : ∀ t, 1 / Real.sqrt (2 * ‖ζ t‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * B ≤ 1)
    (hV : ∀ t, (V t).normAt κ ρ s ≤ ENNReal.ofReal B)
    (hV' : ∀ t, (V t).normAt κ (a * ρ) s ≤ ENNReal.ofReal B)
    (S : ∀ t, JetKernelTreeShellControl (g t) κ s c₁ cΓ)
    (hp : ∀ w, Continuous fun t => p t w)
    (hg : ∀ l m, Continuous fun t => (g t).value l m)
    (hCoeff : ∀ n l z, Continuous fun t => (V t).value n l z)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun t =>
      (((jetKernelCanonicalIntegration (fun _ => g t)).integration 0 (V t)).normalize (ζ t)).value n l z := by
  let f (i : JetPropagatorMarkOneStepIndex) (t : X) :=
    jetPropagatorMarkOneStepDatum (g t) (g t) (V t) (ζ t) 0 i
  have hSum (t : X) (N : ℕ) (l' : Fin N → JetLeg) (z' : Fin N → ℤ × ℤ) :
      Summable fun i => (f i t).value N l' z' := by
    by_cases hN : 2 ≤ N
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      let y : RGAnchoredPositionTuple (k + 1) := ⟨fun j => z' j - z' 0, sub_self _⟩
      obtain ⟨M, hM, hMoment⟩ := coefficientRgSampledWick_degreeMoment_of_normReserve
        p g V ζ hκ.le hρ hs ha hc₁ hcΓ hB hε hζ hζnz hreserve hsmall hV' S k l' y
      have ht (i : JetPropagatorMarkOneStepIndex) :
          ‖(f i t).value (k + 2) l' z'‖ = ‖(f i t).value (k + 2) l' y.val‖ := by
        have h := (f i t).norm_translate (k + 2) l' y.val (z' 0)
        simpa [y] using h
      apply Summable.of_norm
      exact ((hMoment t).1).of_nonneg_of_le (fun i => norm_nonneg _) fun i => by
        rw [ht i]
        simpa only [one_mul, f] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ ha.le : (1 : ℝ) ≤ a ^ coefficientRgSampledWickInputDegree i) (norm_nonneg _)
    · have hzero (i : JetPropagatorMarkOneStepIndex) : (f i t).value N l' z' = 0 :=
        (f i t).support N l' (fun h => hN h.1) z'
      simpa only [hzero] using summable_zero
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let y : RGAnchoredPositionTuple (k + 1) := ⟨fun j => z j - z 0, sub_self _⟩
    let F (t : X) := (((jetKernelCanonicalIntegration (fun _ => g t)).integration 0 (V t)).normalize (ζ t))
    suffices hPinned : Continuous fun t => (F t).value (k + 2) l y.val by
      apply (hPinned.mul (sampledWick_pointwise_character_continuous p hp l (z 0))).congr
      intro t
      simpa [y] using ((F t).translate (k + 2) l y.val (z 0)).symm
    have hPair (t : X) : (g t).perturb (g t) 0 = g t := by
      cases g t
      simp [JetKernelOneStepPairingData.perturb]
    have hC (i : JetPropagatorMarkOneStepIndex) :
        Continuous fun t => (f i t).value (k + 2) l y.val := by
      have h' := (hζc.inv₀ hζnz).pow ((k + 2) / 2)
      cases i with
      | inl i =>
        simp only [f, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hPair,
          JetKernel.normalize, JetKernel.smul]
        exact h'.mul ((sampledWick_colorDatum_pinned_continuous p g V i.datum hκ hρ hs hV S hg
          hCoeff (k + 2) l y.val 0 y.property).const_mul _)
      | inr i =>
        obtain ⟨r, d⟩ := i
        simp only [f, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hPair,
          JetKernel.normalize, JetKernel.smul]
        exact h'.mul ((sampledWick_colorDatum_pinned_continuous p g V d hκ hρ hs hV S hg
          hCoeff (k + 2) l y.val 0 y.property).const_mul _)
    obtain ⟨M, hM, hMoment⟩ := coefficientRgSampledWick_degreeMoment_of_normReserve
      p g V ζ hκ.le hρ hs ha hc₁ hcΓ hB hε hζ hζnz hreserve hsmall hV' S k l y
    have hT := coefficientRgSampledWick_tsum_continuous_of_degreeMoment
      (fun i t => (f i t).value (k + 2) l y.val) ha hM hC hMoment
    have hCarry : Continuous fun t =>
        (ζ t)⁻¹ ^ ((k + 2) / 2) * (V t).value (k + 2) l y.val :=
      ((hζc.inv₀ hζnz).pow ((k + 2) / 2)).mul (hCoeff (k + 2) l y.val)
    apply (hCarry.add hT).congr
    intro t
    change (ζ t)⁻¹ ^ ((k + 2) / 2) * (V t).value (k + 2) l y.val +
      (∑' i, (f i t).value (k + 2) l y.val) = _
    have h := congrArg (fun K : JetKernel (p t) => K.value (k + 2) l y.val)
      (jetPropagatorMarkOneStepDatum_tsum_eq (g t) (g t) (V t) (ζ t) 0 (hSum t))
    change (∑' i, (f i t).value (k + 2) l y.val) = _ at h
    rw [h]
    simp only [hPair, F, JetKernelIntegration.betaKernel, JetKernelIntegration.integration,
      JetKernel.add, JetKernel.normalize]
    ring
  · have hzero (t : X) :
      (((jetKernelCanonicalIntegration (fun _ => g t)).integration 0 (V t)).normalize (ζ t)).value n l z = 0 :=
      JetKernel.support _ n l (fun h => hn h.1) z
    simpa only [hzero] using (continuous_const : Continuous fun _ : X => (0 : ℂ))

end TiltedIsing.Impl.RG
