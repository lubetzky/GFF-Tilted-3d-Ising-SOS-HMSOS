-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedAddress

import TiltedIsing.Impl.RG.CommonSignedTreeMarksAffineEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixAmplitude

/-! # Normal inherited rows through the canonical positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- A uniform joined envelope for the ordinary and distinguished
incoming remainders yields a common outgoing envelope on the literal
ordered replacement addresses. The distinguished input can be scaled
before application of the ordinary counting reserve. -/
theorem KernelChart.item4_inheritedEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M₀ : ℝ), 1 ≤ b → 1 ≤ M₀ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {j : ℕ} {I M Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
        (K : I → Y → JetKernel D.p) (L : M → Y → JetKernel D.p) (tag : Y → I → Bool)
        (g : Y → JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ radius ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 < x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M₀ * s ∧
          ∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (u : Pt) := ‖sineWickCovariance (g y).value a b (l, u) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s u
            Summable G ∧ (∑' u, G u) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        ∀ n : M → ℝ, Summable n → (∀ i, 0 ≤ n i) →
        (∀ y ∈ U, ∀ i, (K i y).IsIrrelevant ∧ wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        (∀ y ∈ U, ∀ i, (L i y).IsIrrelevant ∧ wickJoinedNormAt (L i y) κ b s ≤ ENNReal.ofReal (n i)) →
        (c₁ / cΓ) * ((∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (2 * x + L₀ * ε)) ≤ 1 →
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag y⟩
        let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
        let W (i : SingleMarkStepIx I M) (y : Y) :=
          (V y).endpointMarkedContract (rescalePairing (g y) (ζ y)) (fun l => (L l y).normalize (ζ y)) i
        ∃ v r : SingleMarkStepIx I M → ℝ, Summable v ∧ Summable r ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ r i) ∧
          ∀ y ∈ U, ∀ i, (W i y).normAt κ b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (j + 2) (W i y)) κ b t ≤ ENNReal.ofReal (r i) := by
  obtain ⟨cap, hcap, hstep⟩ := D.item4_positiveShellEnvelope_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap b M₀ hb hM₀ => ?_⟩
  obtain ⟨_, _, hstep⟩ := hstep κ hκ hκcap
  obtain ⟨L₀, hL₀, hstep⟩ := hstep b M₀ hb hM₀
  refine ⟨L₀, hL₀, ?_⟩
  intro j I M Y U H K L tag g hv c₁ cΓ radius ε x hc₁ hcΓ hr hε hε₁ hx hτ s t ζ hH hS hLine
    m hm hm₀ hmx n hn hn₀ hK hL hsmall R V W
  let c := x / (1 + ∑' i, n i)
  have hN : 0 ≤ ∑' i, n i := tsum_nonneg hn₀
  have hden : 0 < 1 + ∑' i, n i := by linarith
  have hc : 0 < c := div_pos hx hden
  have hcn : c * (∑' i, n i) ≤ x := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le).trans_eq ?_
    exact div_mul_cancel₀ _ hden.ne'
  let L' (i : M) (y : Y) := (L i y).smul (c : ℂ)
  let K' (i : I ⊕ M) (y : Y) := Sum.elim (fun i => K i y) (fun i => L' i y) i
  let m' : I ⊕ M → ℝ := Sum.elim m (fun i => c * n i)
  have hm' : Summable m' := Summable.sum m' hm (hn.mul_left c)
  have hm'₀ (i : I ⊕ M) : 0 ≤ m' i := by
    rcases i with i | i
    · exact hm₀ i
    · exact mul_nonneg hc.le (hn₀ i)
  have hmx' : (∑' i, m' i) ≤ 2 * x := by
    rw [Summable.tsum_sum (f := m') hm (hn.mul_left c)]
    change (∑' i, m i) + (∑' i, c * n i) ≤ 2 * x
    rw [tsum_mul_left]
    linarith only [hmx, hcn]
  have hL' y (hy : y ∈ U) i : (L' i y).IsIrrelevant ∧
      wickJoinedNormAt (L' i y) κ b s ≤ ENNReal.ofReal (c * n i) := by
    obtain ⟨hI, hN⟩ := hL y hy i
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha x
        simp only [L', JetKernel.smul, hI.1 a ha x, mul_zero]
      · intro a ha x
        simp only [L', JetKernel.smul, hI.2.1 a ha x, mul_zero]
      · intro a ha x
        simp only [L', JetKernel.smul, hI.2.2 a ha x, mul_zero]
    · dsimp only [L']
      rw [wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
      exact mul_le_mul_right hN _
  have hK' y (hy : y ∈ U) i : (K' i y).IsIrrelevant ∧
      wickJoinedNormAt (K' i y) κ b s ≤ ENNReal.ofReal (m' i) := by
    rcases i with i | i
    · exact hK y hy i
    · exact hL' y hy i
  obtain ⟨v, r, hsV, hsR, hnR, _, hOut⟩ := hstep U H K' (fun _ => false) g hv hc₁ hcΓ hr hε hε₁
    (show 0 ≤ 2 * x by positivity) hτ hH hS hLine m' hm' hm'₀ hmx' hK' hsmall
  let f : SingleMarkStepIx I M → ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M)) := item4InheritedAddress
  have hf : Function.Injective f := item4InheritedAddress_injective
  refine ⟨fun i => c⁻¹ * v (f i), fun i => c⁻¹ * r (f i), (hsV.comp_injective hf).mul_left _,
    (hsR.comp_injective hf).mul_left _, fun i => ⟨mul_nonneg (by positivity) (hnR _).1,
      mul_nonneg (by positivity) (hnR _).2⟩, ?_⟩
  intro y hy i
  have hval := hOut y hy (f i)
  have he := D.item4InheritedAddress_term (H y) (fun i => K i y) (fun i => L' i y) (tag y)
    (rescalePairing (g y) (ζ y)) i
  have he' : (V y).endpointMarkedContract (rescalePairing (g y) (ζ y))
        (fun l => (L' l y).normalize (ζ y)) i = (W i y).smul (c : ℂ) := by
    have hm : (fun l => (L' l y).normalize (ζ y)) =
        fun l => ((L l y).normalize (ζ y)).smul (c : ℂ) := by
      funext l
      apply JetKernel.ext_value
      funext n a x
      simp only [L', JetKernel.normalize, JetKernel.smul]
      ring
    refine (congrArg (fun F => (V y).endpointMarkedContract (rescalePairing (g y) (ζ y)) F i) hm).trans ?_
    exact (V y).item4_endpointMarkedContract_smul (rescalePairing (g y) (ζ y))
      (fun l => (L l y).normalize (ζ y)) (c : ℂ) i
  have hScaled : ((W i y).smul (c : ℂ)).normAt κ b t ≤ ENNReal.ofReal (v (f i)) ∧
      wickJoinedNormAt (D.rem (j + 2) ((W i y).smul (c : ℂ))) κ b t ≤ ENNReal.ofReal (r (f i)) := by
    have h := he.trans he'
    exact ⟨(congrArg (fun Z : JetKernel D.p => Z.normAt κ b t) h) ▸ hval.1,
      (congrArg (fun Z : JetKernel D.p => wickJoinedNormAt (D.rem (j + 2) Z) κ b t) h) ▸ hval.2⟩
  have hc' : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hmul (a w : ENNReal) (ha : ENNReal.ofReal c * a ≤ w) :
      a ≤ ENNReal.ofReal c⁻¹ * w := by
    have he := mul_le_mul_right ha (ENNReal.ofReal c)⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_inv_of_pos hc] at he
    exact he
  rw [JetKernel.smul_normAt, D.rem_smul, wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hScaled
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  exact ⟨hmul _ _ hScaled.1, hmul _ _ hScaled.2⟩

end TiltedIsing.Impl.RG.Packet3
