-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingInput
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Tactic

/-! # A common scale window for the causal reference normalization

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The scalar estimated before
the next normalization has no bare local carry. Its quadratic bound on a
prescribed prefix closes the small-ratio condition for the generated
history on one coupling interval, uniformly in the scale.
-/

public section

open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem referenceCanonicalScalar_le_of_prefix
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (bounds : @JetFlowCalculusBounds (jetF54SamplingKernel D) C) :
    ∃ M : ℝ, 0 < M ∧ ∀ (l z : ℕ → ℝ) (j : ℕ) (e : ℝ),
      0 ≤ e → e ≤ C.ε₀ →
      (∀ h ≤ j, |l h| ≤ e) → (∀ h ≤ j, |z h| ≤ e) →
      (∀ h, h ≤ j → Nonempty (JetKernelTreeShellControl
        (criticalCanonicalReferencePairing D z h) C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
      |criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l z j)| ≤
        M * e ^ 2 := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨CL, hCL, hscalar⟩ := criticalReferenceComplexScalarReadout_le_of_oneStepEstimate C.κ C.κ_pos
  let L := ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
  have hL : 0 < L := by
    apply norm_pos_iff.mpr
    intro h
    have hz : D.shell.differential 0 (jetMomentumBasis 0) =
        D.shell.differential 0 0 := by rw [map_zero]; exact h
    have hzero := (D.shell.differential_bijective 0).1 hz
    simp [jetMomentumBasis] at hzero
  let B := C.C₁ * C.CLoc ^ 2
  let A := C.CLoc + B
  let Gs := 4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2
  let M := 1 + CL * C.ρ⁻¹ ^ 2 * (Gs * B + 2 * (C.c₁ / C.cΓ) * A ^ 2) / L
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hloc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hcR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hB : 0 ≤ B := by
    unfold B JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos, sub_pos.mpr hq]
  refine ⟨M, by dsimp [M, Gs]; positivity [C.c₁_pos, C.cΓ_pos], ?_⟩
  intro l z j e he heC hl hz hshell
  let g := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration g
  let H := criticalCanonicalReadoutHistory l z j
  let I₀ := JetKernel.zero D.shell.p
  let I := G.irrelevantFlow D.shell H I₀ j
  let V := G.flowInput D.shell H I₀ j
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hζ (h : ℕ) (_ : h ≤ j) : ‖H.normalization h - 1‖ ≤ e := by
    by_cases ht : h < j
    · simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, ht,
        Complex.norm_real, Real.norm_eq_abs] using hz (h + 1) (Nat.succ_le_of_lt ht)
    · simpa [H, criticalCanonicalReadoutHistory, ht] using he
  have hl' (h : ℕ) (hh : h ≤ j) : ((H.localCoefficients h).magnitude : ℝ) ≤ e := by
    simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory,
      JetLocalCoefficients.magnitude, Pi.zero_def, Complex.norm_real, Real.norm_eq_abs] using hl h hh
  have hI₀ : I₀.IsIrrelevant := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hbranch := (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le
  have hflow := jetFlowFrom_norm_bound_of_shellControl C g D.shell H I₀ j e 0
    he heC le_rfl (by positivity [C.cS_pos]) hI₀
    (by simp [I₀]) (fun h hh => (hshell h hh).some)
    (fun h _ => jetF54SamplingKernel_valid D (h + 1))
    (fun h _ => bounds.trim_bound D.shell h (jetF54SamplingKernel_valid D (h + 1)) D.shell.p)
    hζ hl' hbranch j (Nat.le_succ j)
  rw [← hI₀.trim_eq (D := D.shell) (k := 0),
    jetFlowFrom_eq_irrelevantFlowWithSampling] at hflow
  have hI : I.normAt C.κ C.ρ s ≤ ENNReal.ofReal (B * e ^ 2) := by
    simpa only [I, G, s, B, zero_mul, mul_zero, zero_add, mul_pow, mul_assoc] using hflow
  have hV : V.normAt C.κ C.ρ s ≤ ENNReal.ofReal (C.CLoc * e + B * e ^ 2) := by
    apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans
    rw [ENNReal.ofReal_add (mul_nonneg hloc he) (mul_nonneg hB (sq_nonneg e))]
    exact add_le_add ((JetKernel.localize_normAt_le _ _ _ _ hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl' j le_rfl) hloc))) hI
  have hx : 0 ≤ C.CLoc * e + B * e ^ 2 := by positivity
  have hratio := (div_pos C.c₁_pos C.cΓ_pos).le
  have hsmall : C.c₁ / C.cΓ * (C.CLoc * e + B * e ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hratio).trans hbranch
    simpa only [B, mul_pow, mul_zero, add_zero, zero_add, mul_assoc] using
      jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) j
  have he96 : e ≤ 1 / 96 := heC.trans (bounds.radius_le.trans (by norm_num))
  have hres : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve (1 : ℂ) (by norm_num : ‖(1 : ℂ) - 1‖ ≤ 1 / 96)
    linarith [C.gram_reserve]
  have h := hscalar D g j I (l j : ℂ) C.ρ C.c₁ C.cΓ jetKernelOneStepSelfConstant e
    (C.CLoc * e + B * e ^ 2) (B * e ^ 2)
    ((hshell j le_rfl).some.oneStepEstimate C.ρ e 1 hρ he96) he hres
    C.rho_ge_one hCs hx (mul_nonneg hB (sq_nonneg e)) hV hI
    (G.irrelevantFlow_isIrrelevant D.shell H I₀ j) hratio hsmall
  change ‖(-((G.integration j V).localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
    linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤ _ at h
  rw [neg_div, norm_neg] at h
  have he1 : e ≤ 1 := he96.trans (by norm_num)
  have hxle : C.CLoc * e + B * e ^ 2 ≤ A * e := by
    have hsq : e ^ 2 ≤ e := by nlinarith only [mul_nonneg he (sub_nonneg.mpr he1)]
    have hb := mul_le_mul_of_nonneg_left hsq hB
    dsimp only [A]
    linarith
  have hx2 := pow_le_pow_left₀ hx hxle 2
  have hc : 0 ≤ CL * C.ρ⁻¹ ^ 2 := by positivity
  have hb := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 2 * (C.c₁ / C.cΓ) by positivity)
  have hd := mul_le_mul_of_nonneg_left (add_le_add_right hb (Gs * (B * e ^ 2))) hc
  apply (Complex.abs_re_le_norm _).trans (h.trans ?_)
  apply (div_le_div_of_nonneg_right hd hL.le).trans
  have heq : CL * C.ρ⁻¹ ^ 2 * (Gs * (B * e ^ 2) + 2 * (C.c₁ / C.cΓ) * (A * e) ^ 2) / L =
      (M - 1) * e ^ 2 := by dsimp only [M]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg e)

/-- §5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. On the actual reference recursion,
one positive radius works for every terminal scale. If all prescribed
quartics lie in a smaller radius `e`, the generated scalar coordinates
lie in the same radius. This applies to the base chart used for 
determinant transport with zero initial irrelevant interaction. -/
theorem criticalCanonicalReferenceNormalization_uniform_window (D : AdaptedInfraredCutoffData) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ (l : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ h, |l h| ≤ e) →
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
        (∀ j, |R.z j| ≤ e) ∧ (∀ j, 0 < R.Z j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨b, κ, c₁, cΓ, hb, hκ, h₁, hΓ, hShell⟩ := criticalCausalShells_sourceRGShellBounds D
  obtain ⟨a, ha, hC⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, bounds⟩ := hC ⟨min a κ, lt_min ha hκ⟩ (min_le_left _ _)
    c₁ cΓ h₁ hΓ
  obtain ⟨M, hM, hscalar⟩ := referenceCanonicalScalar_le_of_prefix D C bounds
  let r := min b (min C.ε₀ M⁻¹)
  have hr : 0 < r := lt_min hb (lt_min C.epsilon_pos (inv_pos.mpr hM))
  have hrC : r ≤ C.ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r < 1 := (hrC.trans bounds.radius_le).trans_lt (by norm_num)
  refine ⟨r, hr, hr1, ?_⟩
  intro l e he her hl R
  have hstep (j : ℕ) : R.z (j + 1) = criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D l R.z j) := by
    have hp (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j + 1) => u i.val) k = u k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(R.step j).1]
    exact congrArg (criticalReferenceScalarReadout D j)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D j (hp l) (hp R.z))
  have hz (k : ℕ) : |R.z k| ≤ e := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa only [R.z_zero, abs_zero] using he
      | succ j =>
        have hp (h : ℕ) (hh : h ≤ j) := ih h (Nat.lt_succ_of_le hh)
        have hh := hShell R.z (criticalCumulativeNormalization R.z) R.z_zero rfl
          (fun _ => rfl) true j (fun k hk => (hp k hk).trans (her.trans (min_le_left _ _)))
        have hcontrol (k : ℕ) (hk : k ≤ j) : Nonempty (JetKernelTreeShellControl
            (criticalCanonicalReferencePairing D R.z k) C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
          rw [hC₁, hCΓ]
          exact referencePlanar_shellControl_mono (hh k hk).1.2.some C.κ_pos.le
            (hCκ.trans_le (min_le_right _ _))
        rw [hstep]
        refine (hscalar l R.z j e he (her.trans hrC) (fun k _ => hl k) hp hcontrol).trans ?_
        have heM : e ≤ M⁻¹ := her.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hm : M * e ≤ 1 := by
          rw [mul_comm]
          exact (le_div_iff₀ hM).mp (by simpa only [one_div] using heM)
        nlinarith only [mul_le_mul_of_nonneg_right hm he]
  exact ⟨hz, (criticalReferenceNormalization_ratio_of_jet_bound R (her.trans_lt hr1)
    (fun j => hz (j + 1))).1⟩

/-- Statement (eq. (5.17) [`eq:reference-constant-history`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
For the physical family, the comparison of the pre-trim symbols is
tested at the scalar history generated by the zero member. The
smallness and positivity of this history are supplied internally on
one rescaled coupling interval for all members and all scales. The
comparison still takes the scalar-slope and signed symbol identities
on that interval. With S2, the physical radius is `ε * Δmin` and the
physical constant is `C / Δmin`. -/
theorem criticalMovingReferenceBeta_uniform_of_S2_and_admissiblePretrimSymbols
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (η b : ℝ) (hη : 0 < η) (hb : 0 < b)
    (hsymbols :
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := fun y => |(D y).A.toLinearEquiv.toLinearMap.det|
      ∀ y u, |u| ≤ η →
        let l := fun _ : ℕ => Δ y * u
        let l₀ := fun _ : ℕ => Δ y₀ * u
        let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
        (∀ k, |R₀.z k| ≤ b) → (∀ k, 0 < R₀.Z k) → ∀ j : ℕ,
          let U := criticalCanonicalReferenceUnrescaled (D y) l R₀.z j
          let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z j
          (∃ z : ℝ, HasFDerivAt
            (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
            ((z : ℂ) • (D y₀).shell.differential 0) 0) ∧
          (∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
            U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
              U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => (D y₀).A.symm ((D y).A q))) ∧
          U.symbol 3 id 0 = ((Δ y / Δ y₀ : ℝ) : ℂ) * U₀.symbol 3 id 0) :
    let Δmin := criticalMovingReferenceDetMin F.source
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ y t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
  have hΔ₀ : 0 < Δ₀ := (criticalMovingReferenceDetMin_pos F.source).trans_le
    (criticalMovingReferenceDetMin_le_of_physicalChart F y₀ (D y₀) (hchart y₀))
  obtain ⟨r, hr, _, hwindow⟩ := criticalCanonicalReferenceNormalization_uniform_window (D y₀)
  let η₀ := min η (min r b / Δ₀)
  have hη₀ : 0 < η₀ := lt_min hη (div_pos (lt_min hr hb) hΔ₀)
  apply criticalMovingReferenceBeta_uniform_of_S2_and_smallCouplingScaling
    S2 w F hsource D hchart η₀ hη₀
  dsimp only
  intro y u hu j
  have he : |Δ₀ * u| ≤ min r b := by
    rw [abs_mul, abs_of_pos hΔ₀, mul_comm]
    exact (le_div_iff₀ hΔ₀).mp (hu.trans (min_le_right _ _))
  obtain ⟨hz, hZ⟩ := hwindow (fun _ => Δ₀ * u) |Δ₀ * u| (abs_nonneg _)
    (he.trans (min_le_left _ _)) (fun _ => le_rfl)
  have h := normalizedPureReferenceBeta_determinant_scaling_of_pretrimSymbols (D y) (D y₀) u
    (hsymbols y u (hu.trans (min_le_left _ _))
      (fun k => (hz k).trans (he.trans (min_le_right _ _))) hZ)
  exact congrFun h j

end TiltedIsing.Impl.RG
