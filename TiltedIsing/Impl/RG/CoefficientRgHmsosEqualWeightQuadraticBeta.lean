-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightNonreferenceBeta
public import TiltedIsing.Impl.RG.CoefficientRgQuadraticBetaComparison
import TiltedIsing.Impl.RG.CriticalFlowComplexMassReadout
import TiltedIsing.Impl.RG.CoefficientRgCurvatureRestartedReadout
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelHistoryLocalIdentification
import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # The quadratic endpoint comparison on the physical equal-weight chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ENNReal

private theorem complexLocalMagnitude_le
    (H : SourceCriticalComplexHistory) (i : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hq : ‖H.q i‖ ≤ e) (hl : ‖H.lambda i‖ ≤ e) :
    ((⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩ :
      JetLocalCoefficients).magnitude : ℝ) ≤ e := by
  let E : NNReal := ⟨e, he⟩
  change _ ≤ E.val
  apply NNReal.coe_le_coe.mpr
  unfold JetLocalCoefficients.magnitude
  refine max_le (max_le (Finset.sup_le ?_) (Finset.sup_le ?_)) hl
  · intro w _
    change ‖(H.q i).1 w / 2‖ ≤ e
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h := (norm_le_pi_norm (H.q i).1 w).trans ((le_max_left _ _).trans hq)
    linarith
  · intro wa _
    change ‖(H.q i).2 wa.1 wa.2‖ ≤ e
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans ((le_max_right _ _).trans hq))

private theorem complexLocalCarry_eq
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (hs : 0 < s) (l : JetLocalCoefficients) (ζ : ℂ) :
    jetFlowLocalEncode (((JetKernel.localize p s l).normalize ζ).localReadout (s / 2)) =
      (ζ⁻¹ • ((2 : ℂ) • l.nu), ζ⁻¹ • l.slope, ζ⁻¹ ^ 2 * l.quartic) := by
  rw [JetKernel.localReadout_normalize]
  have he : jetFlowLocalEncode ((JetKernel.localize p s l).localReadout (s / 2)) =
      ((2 : ℂ) • l.nu, l.slope, l.quartic) := by
    apply Prod.ext
    · funext w
      change (JetKernel.localize p s l).symbol 1 _ 0 / (((s / 2 : ℝ)) : ℂ) = 2 * l.nu w
      rw [JetKernel.localize_quadratic_symbol]
      simp only [Pi.zero_apply, jetMomentumCoordinate, Prod.fst_zero, Prod.snd_zero,
        ite_self, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    · change (jetFlowLocalEncode ((JetKernel.localize p s l).localReadout s)).2 = _
      rw [JetKernel.localReadout_localize p s hs.ne']
      rfl
  rw [he]
  rfl

private theorem complexMassBeta_eq_of_sampledFlow
    (C : JetFlowConstants) (D : AdaptedInfraredCutoffData)
    (H : SourceCriticalComplexHistory) (j : ℕ) :
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let G := sourceRGIntegration D (criticalComplexShells D z false)
    let T : JetKernelPrescribedHistory :=
      ⟨fun i => ⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩,
        fun i => if i < j then 1 + z (i + 1) else 1⟩
    let E := JetKernel.zero D.shell.p
    let L := JetKernel.localize D.shell.p (infraredScale D.shell j) (T.localCoefficients j)
    let s := infraredScale D.shell (j + 1)
    ∀ (J : JetKernel D.shell.p),
      @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell T E j = J →
      J.FiniteAt C.κ C.ρ (infraredScale D.shell j) →
      ((L.add J).normalize ζ).FiniteAt C.κ C.ρ s →
      (G.betaKernel j ζ (L.add J)).FiniteAt C.κ C.ρ s →
      ∀ w, (sourceCriticalComplexNonreferenceBeta D E H j).1 w =
        2 * ((G.betaKernel j ζ (L.add J)).localReadout s).nu w +
          (2 / ζ - 2) * (H.q j).1 w := by
  intro z ζ G T E L s J hprefix hJ hX hβ w
  have h := sourceCriticalComplexNonreferenceBeta_mass_eq_of_finiteAt
    D E H j w C.κ C.ρ C.κ_pos (zero_lt_one.trans_le C.rho_ge_one)
  dsimp only at h
  change (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _
    G D.shell T E j).FiniteAt C.κ C.ρ (infraredScale D.shell j) →
    ((@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
      G D.shell T E j).normalize ζ).FiniteAt C.κ C.ρ s →
    (G.betaKernel j ζ (@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
      G D.shell T E j)).FiniteAt C.κ C.ρ s →
    (sourceCriticalComplexNonreferenceBeta D E H j).1 w =
      2 * ((G.betaKernel j ζ (@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
        G D.shell T E j)).localReadout s).nu w + (2 / ζ - 2) * (H.q j).1 w at h
  have hinput : @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
      G D.shell T E j = L.add J := by
    change L.add (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _
      G D.shell T E j) = _
    rw [hprefix]
  rw [hinput, hprefix] at h
  exact h hJ hX hβ

set_option backward.isDefEq.respectTransparency false in
private theorem complexOutput_carry_and_massBeta
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) (z : ℕ → ℂ) (j : ℕ)
    (hl : ∀ i ≤ j, ((⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩ :
      JetLocalCoefficients).magnitude : ℝ) ≤ C.ε₀)
    (hz : ∀ i ≤ j + 1, ‖z i‖ ≤ C.ε₀)
    (hS : ∀ i ≤ j, JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let G := jetKernelCanonicalIntegration (fun i => sourceRGShellPairing D (criticalComplexShells D z false i))
    let T : JetKernelPrescribedHistory :=
      ⟨fun i => ⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩,
        fun i => 1 + z (i + 1)⟩
    let ζ := T.normalization j
    let E := JetKernel.zero D.shell.p
    (criticalComplexOutputReadout D H E z false j =
      (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, ζ⁻¹ ^ 2 * H.lambda j) +
        jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell T E j)) ∧
    (z = criticalComplexScalarHistory D H.lambda → ∀ w,
      (sourceCriticalComplexNonreferenceBeta D E H j).1 w =
        2 * (jetFlowBetaFromWithSampling G D.shell T E j).nu w +
          (2 / ζ - 2) * (H.q j).1 w) := by
  intro inst G T ζ
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  let g := fun i => sourceRGShellPairing D (criticalComplexShells D z false i)
  let E := JetKernel.zero D.shell.p
  let T₀ : JetKernelPrescribedHistory :=
    ⟨T.localCoefficients, fun i => if i < j then 1 + z (i + 1) else 1⟩
  let s := infraredScale D.shell
  let J := jetFlowFromWithSampling G D.shell T E j
  let L := JetKernel.localize D.shell.p (s j) (T.localCoefficients j)
  have hZtrim : E.trim D.shell 0 = E :=
    E.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
      (fun _ _ _ h => absurd rfl h) D.shell 0
  have hpre : G.irrelevantFlow D.shell T₀ E j = G.irrelevantFlow D.shell T E j :=
    canonicalIrrelevantFlow_congr_prefix D.shell E j (g := g) (g' := g)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by simp [T₀, T, hi])
  have hflow : J = G.irrelevantFlow D.shell T E j := by
    change jetFlowFromWithSampling G D.shell T E j = _
    rw [show jetFlowFromWithSampling G D.shell T E j =
      jetFlowFromWithSampling G D.shell T (E.trim D.shell 0) j from
      congrArg (fun K => jetFlowFromWithSampling G D.shell T K j) hZtrim.symm]
    exact jetFlowFrom_eq_irrelevantFlowWithSampling G D.shell T E j
  have hprefix : @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _
      G D.shell T₀ E j = J := by
    rw [← coefficientRgReferenceSampler_flow, hpre, ← hflow]
  have hraw : criticalComplexOutputReadout D H E z false j =
      jetFlowLocalEncode (((G.integration j (L.add J)).normalize ζ).localReadout (s (j + 1))) := by
    unfold criticalComplexOutputReadout criticalComplexCanonicalUnrescaled
    change jetFlowLocalEncode (((G.integration j (L.add
      (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _
        G D.shell T₀ E j))).normalize ζ).localReadout _) = _
    rw [hprefix]
  have hζ i (hi : i ≤ j) : ‖T.normalization i - 1‖ ≤ C.ε₀ := by
    change ‖1 + z (i + 1) - 1‖ ≤ _
    rw [add_sub_cancel_left]
    exact hz _ (Nat.succ_le_succ hi)
  have hd i (_ : i ≤ j) := coefficientRgReferenceSampler_valid D (i + 1)
  have htrim i (hi : i ≤ j) := bounds.trim_bound D.shell i (hd i hi) D.shell.p
  have h0 : ‖(0 : JetKernelTreeFlowSpace D.shell.p C D.shell 0)‖ ≤ 3 * C.cS * C.ε₀ := by
    rw [norm_zero]
    positivity [C.cS_pos, C.epsilon_pos]
  obtain ⟨hJ, hβ⟩ := coefficientRgSampledSuffix_finite_of_calculusBounds C bounds g D.shell T j
    hS hd htrim hl hζ 0 h0
  change J.FiniteAt C.κ C.ρ (s j) at hJ
  change (G.betaKernel j ζ (L.add J)).FiniteAt C.κ C.ρ (s (j + 1)) at hβ
  have hs i : 0 < s i := div_pos D.shell.dStar.property (by positivity)
  have hρ := zero_lt_one.trans_le C.rho_ge_one
  have hIr : J.IsIrrelevant := hflow ▸ G.irrelevantFlow_isIrrelevant D.shell T E j
  have hJ' : (J.normalize ζ).FiniteAt C.κ C.ρ (s (j + 1)) := by
    change (J.normalize ζ).FiniteAt C.κ C.ρ (infraredScale D.shell (j + 1))
    rw [infraredScale_succ]
    exact (hIr.carry_bound ζ ((hζ j le_rfl).trans (C.epsilon_le.trans (min_le_left _ _)))
      C.κ C.ρ (s j) C.κ_pos.le hρ.le (hs j)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)
  have hL := JetKernel.normalize_localize_finiteAt D.shell.p (s j) (T.localCoefficients j)
    ζ C.κ C.ρ (s (j + 1))
  have hsplit : (G.integration j (L.add J)).normalize ζ =
      ((L.normalize ζ).add (J.normalize ζ)).add (G.betaKernel j ζ (L.add J)) := by
    apply JetKernel.ext_value
    funext n labels sites
    simp only [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernel.normalize,
      JetKernel.add, mul_add, add_assoc]
  have hB : jetFlowBetaFromWithSampling G D.shell T E j =
      (G.betaKernel j ζ (L.add J)).localReadout (s (j + 1)) := by
    change (((G.integration j (L.add J)).normalize ζ).add (((L.add J).normalize ζ).smul (-1))).localReadout _ = _
    rw [G.integration_sub_input]
  constructor
  · rw [hraw, hB, hsplit,
      jetPropagatorMark_readout_add _ _ C.κ C.ρ _ _ C.κ_pos hρ (hs _) (hL.add hJ' (hs _).le) hβ,
      jetPropagatorMark_readout_add _ _ C.κ C.ρ _ _ C.κ_pos hρ (hs _) hL hJ',
      (hIr.normalize ζ).localReadout_eq_zero hJ' C.κ_pos hρ (hs _) (s (j + 1))]
    have hcarry : jetFlowLocalEncode ((L.normalize ζ).localReadout (s (j + 1))) =
        (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, ζ⁻¹ ^ 2 * H.lambda j) := by
      rw [show s (j + 1) = s j / 2 from infraredScale_succ D.shell j, complexLocalCarry_eq _ (hs j)]
      apply Prod.ext
      · funext w
        change ζ⁻¹ * (2 * ((H.q j).1 w / 2)) = ζ⁻¹ * (H.q j).1 w
        ring
      · rfl
    change jetFlowLocalEncode ((L.normalize ζ).localReadout (s (j + 1))) + (0 : JetFlowLocalVector) + _ =
      (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, ζ⁻¹ ^ 2 * H.lambda j) + _
    rw [add_zero, hcarry]
  · intro hz_eq w
    have hX : ((L.add J).normalize ζ).FiniteAt C.κ C.ρ (s (j + 1)) := by
      rw [JetKernel.normalize_add]
      exact hL.add hJ' (hs _).le
    rw [congrArg (fun X : JetLocalCoefficients => X.nu w) hB]
    subst z
    exact complexMassBeta_eq_of_sampledFlow C D H j J hprefix hJ hX hβ w

/-- The relevant coordinate in the real causal beta is read in the
outgoing half-chart scale. Converting the complex outer-chart readout
to that scale multiplies its mass by two. This identity concerns
the actual normalized kernel units (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexReadout_mass_in_halfChart
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory)
    (V : JetKernel D.shell.p) (z : ℕ → ℂ) (reference : Bool) (j : ℕ) (w : Fin 2) :
    let K := (criticalComplexCanonicalUnrescaled D H V z reference j).normalize (1 + z (j + 1))
    (K.localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1))).nu w =
      2 * (criticalComplexOutputReadout D H V z reference j).1 w := by
  intro K
  rw [criticalHalfCutoff_scale, infraredScale_succ]
  change K.symbol 1 (jetQuadraticLabels w) 0 / (((infraredScale D.shell (j + 1) / 2 : ℝ)) : ℂ) =
    2 * (K.symbol 1 (jetQuadraticLabels w) 0 / (infraredScale D.shell (j + 1) : ℂ))
  push_cast
  ring

/-- The signed complex mass increment with units (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). The contracted contribution uses the
sampled outer-chart readout and is doubled at the outgoing half-chart
boundary. The remaining term is the field-rescaling drift. -/
theorem coefficientRgComplexBeta_mass_eq_of_sampledBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) (j : ℕ) (w : Fin 2)
    (hl : ∀ i ≤ j, ((⟨fun f => (H.q i).1 f / 2, (H.q i).2, H.lambda i⟩ :
      JetLocalCoefficients).magnitude : ℝ) ≤ C.ε₀)
    (hz : ∀ i ≤ j + 1, ‖criticalComplexScalarHistory D H.lambda i‖ ≤ C.ε₀)
    (hS : ∀ i ≤ j, JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (criticalComplexScalarHistory D H.lambda) false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let z := criticalComplexScalarHistory D H.lambda
    let G := jetKernelCanonicalIntegration (fun i => sourceRGShellPairing D (criticalComplexShells D z false i))
    let T : JetKernelPrescribedHistory :=
      ⟨fun i => ⟨fun f => (H.q i).1 f / 2, (H.q i).2, H.lambda i⟩, fun i => 1 + z (i + 1)⟩
    (sourceCriticalComplexNonreferenceBeta D (JetKernel.zero D.shell.p) H j).1 w =
      2 * (jetFlowBetaFromWithSampling G D.shell T (JetKernel.zero D.shell.p) j).nu w +
        (2 / (1 + z (j + 1)) - 2) * (H.q j).1 w := by
  intro inst z G T
  exact (complexOutput_carry_and_massBeta C bounds D H z j hl hz hS).2 rfl w

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic endpoint term on the physical sampled recursion
has the scale convolution required by the complex nonreference
comparison. It uses the same signed terminal readout and normalization
with the propagated quadratic carry in the outgoing outer-chart units
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgComplexQuadraticEndpoint_le_of_sampledBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) (z : ℕ → ℂ)
    (j : ℕ) (e : ℝ) (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hq : ∀ i ≤ j, ‖H.q i‖ ≤ e) (hl : ∀ i ≤ j, ‖H.lambda i‖ ≤ e)
    (hz : ∀ i ≤ j + 1, ‖z i‖ ≤ e)
    (hS : ∀ i ≤ j, JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) :
    let ζ := 1 + z (j + 1)
    let Z := JetKernel.zero D.shell.p
    let P : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
    ‖criticalComplexOutputReadout D H Z z false j -
      criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda) Z z false j - P‖ ≤
      (C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) * (C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.CLoc) *
        e * (∑ k ∈ Finset.range (j + 1),
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) * ‖H.q k‖) := by
  intro ζ Z P
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  let g i := sourceRGShellPairing D (criticalComplexShells D z false i)
  let G := jetKernelCanonicalIntegration g
  let HP := criticalComplexPureHistory H.lambda
  let T : JetKernelPrescribedHistory :=
    ⟨fun i => ⟨fun w => (HP.q i).1 w / 2, (HP.q i).2, HP.lambda i⟩,
      fun i => 1 + z (i + 1)⟩
  let U : JetKernelPrescribedHistory :=
    ⟨fun i => ⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩,
      T.normalization⟩
  let M (i : Fin (j + 1)) : JetFlowLocalVector := (fun w => (H.q i).1 w / 2, (H.q i).2, 0)
  have hd i (_ : i ≤ j) := coefficientRgReferenceSampler_valid D (i + 1)
  have htrim i (hi : i ≤ j) := bounds.trim_bound D.shell i (hd i hi) D.shell.p
  have hread (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (infraredScale D.shell j / 2)) :=
    bounds.readout_bound D.shell.p K _ (half_pos (div_pos D.shell.dStar.property (by positivity))) hK
  have hn i (hi : i ≤ j) : ‖T.normalization i - 1‖ ≤ e := by
    change ‖1 + z (i + 1) - 1‖ ≤ e
    rw [add_sub_cancel_left]
    exact hz (i + 1) (Nat.succ_le_succ hi)
  have hloc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) (hi : i ≤ j) :
      (((jetFlowHistoryAdd T j (fun k => ((t : ℂ) • M k, 0))).localCoefficients i).magnitude : ℝ) ≤ e := by
    let Q : SourceCriticalComplexHistory := ⟨fun k => (t : ℂ) • H.q k, H.lambda⟩
    have hQt : ‖Q.q i‖ ≤ e := by
      change ‖(t : ℂ) • H.q i‖ ≤ e
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hq i hi)
    have h := complexLocalMagnitude_le Q i e he hQt (hl i hi)
    convert h using 2
    simp only [jetFlowHistoryAdd, dite_eq_left (Nat.lt_succ_of_le hi)]
    simp [T, HP, M, Q, criticalComplexPureHistory, jetFlowLocalEncode, jetFlowLocalDecode,
      Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Pi.zero_def]
    congr 2
  have hT : ∀ i ≤ j, ((T.localCoefficients i).magnitude : ℝ) ≤ C.ε₀ := by
    intro i hi
    exact (complexLocalMagnitude_le HP i e he (by simpa [HP, criticalComplexPureHistory] using he)
      (hl i hi)).trans heC
  have hU : ∀ i ≤ j, ((U.localCoefficients i).magnitude : ℝ) ≤ C.ε₀ := by
    intro i hi
    exact (complexLocalMagnitude_le H i e he (hq i hi) (hl i hi)).trans heC
  have hlocU i (hi : i ≤ j) :
      (jetFlowHistoryAdd T j (fun k => (M k, 0))).localCoefficients i = U.localCoefficients i := by
    simp only [jetFlowHistoryAdd, dite_eq_left (Nat.lt_succ_of_le hi)]
    simp [T, U, HP, M, criticalComplexPureHistory, jetFlowLocalEncode, jetFlowLocalDecode,
      ← Pi.zero_def]
  have hnormU i : (jetFlowHistoryAdd T j (fun k => (M k, 0))).normalization i = U.normalization i := by
    simp [jetFlowHistoryAdd, T, U]
  have hcmp := coefficientRgSampledBeta_quadraticDifference_le C bounds g D.shell T j
    hS hd htrim hread he heC M (fun _ => rfl) hloc hn
  have hpref : jetFlowBetaFromWithSampling G D.shell
      (jetFlowHistoryAdd T j (fun k => (M k, 0))) Z j =
      jetFlowBetaFromWithSampling G D.shell U Z j := by
    -- Both signed beta maps depend only on the local data and ratios through j.
    let P := jetFlowHistoryAdd T j (fun k => (M k, 0))
    have hflow : G.irrelevantFlow D.shell P Z j = G.irrelevantFlow D.shell U Z j :=
      canonicalIrrelevantFlow_congr_prefix D.shell Z j (g := g) (g' := g)
        (fun _ _ => rfl) (fun i hi => hlocU i hi.le) (fun i _ => hnormU i)
    change jetFlowBetaFromWithSampling G D.shell P Z j = _
    have hZ : Z.trim D.shell 0 = Z :=
      Z.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
        (fun _ _ _ h => absurd rfl h) D.shell 0
    have hf (A : JetKernelPrescribedHistory) : jetFlowFromWithSampling G D.shell A Z j =
        G.irrelevantFlow D.shell A Z j := by
      simpa only [hZ] using jetFlowFrom_eq_irrelevantFlowWithSampling G D.shell A Z j
    dsimp only [jetFlowBetaFromWithSampling]
    rw [hf P, hf U, hflow, hlocU j le_rfl, hnormU j]
  change ‖jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell
      (jetFlowHistoryAdd T j (fun k => (M k, 0))) Z j) -
    jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell T Z j)‖ ≤ _ at hcmp
  rw [hpref] at hcmp
  have hzC i (hi : i ≤ j + 1) := (hz i hi).trans heC
  rw [(complexOutput_carry_and_massBeta C bounds D H z j hU hzC hS).1,
    (complexOutput_carry_and_massBeta C bounds D HP z j hT hzC hS).1]
  change ‖(ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, ζ⁻¹ ^ 2 * H.lambda j) +
      jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell U Z j) -
    ((ζ⁻¹ • (HP.q j).1, ζ⁻¹ • (HP.q j).2, ζ⁻¹ ^ 2 * HP.lambda j) +
      jetFlowLocalEncode (jetFlowBetaFromWithSampling G D.shell T Z j)) - P‖ ≤ _
  have hcarry : (ζ⁻¹ • (HP.q j).1, ζ⁻¹ • (HP.q j).2, ζ⁻¹ ^ 2 * HP.lambda j) =
      ((0, 0, ζ⁻¹ ^ 2 * H.lambda j) : JetFlowLocalVector) := by
    simp [HP, criticalComplexPureHistory]
  have hP : (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, ζ⁻¹ ^ 2 * H.lambda j) =
      P + (0, 0, ζ⁻¹ ^ 2 * H.lambda j) := by
    simp [P]
  rw [hcarry, hP, show ∀ (P A B L : JetFlowLocalVector), P + L + A - (L + B) - P = A - B by
    intros; abel]
  apply hcmp.trans
  have hdec : jetFlowDecay ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hq0 : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hC₁ : 0 ≤ C.C₁ := by
    have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
    have hgap : 0 < 1 - jetFlowDecay := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    unfold JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity [C.CL_pos, C.c₁_pos, C.cΓ_pos, C.epsilon_pos])
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul (pow_le_pow_left₀ hq0 hdec _) ?_ (norm_nonneg _) (pow_nonneg (hq0.trans hdec) _)
  change max ‖fun w => (H.q k).1 w / 2‖ (max ‖(H.q k).2‖ ‖(0 : ℂ)‖) ≤ ‖H.q k‖
  rw [norm_zero, max_eq_left (norm_nonneg _)]
  apply max_le _ (le_max_right _ _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (H.q k))).mpr ?_
  intro w
  change ‖(H.q k).1 w / 2‖ ≤ ‖H.q k‖
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans
    ((norm_le_pi_norm _ _).trans (le_max_left _ _))

end TiltedIsing.Impl.RG
