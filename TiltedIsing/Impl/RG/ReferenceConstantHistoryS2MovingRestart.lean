-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingScaling
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Coordinate transport through the reference restart

The comparison is on the two kernel symbols, with momenta related by the
physical linear chart. The Taylor polynomial in the next integration is the
one read from the actual normalized output.
-/

public section

open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem referenceFourier_differentiableAt {ι : Type*}
    (c : ι → ℂ) (L : ι → (ℝ × ℝ) →L[ℝ] ℝ)
    (hc : Summable (fun i => ‖c i‖)) (hL : Summable (fun i => ‖c i‖ * ‖L i‖)) :
    DifferentiableAt ℝ (fun q => ∑' i, c i * Complex.exp (Complex.I * (L i q : ℂ))) 0 := by
  let d (i : ι) (q : ℝ × ℝ) :=
    (c i * Complex.exp (Complex.I * (L i q : ℂ)) * Complex.I) •
      (Complex.ofRealCLM.comp (L i))
  have hd (i : ι) (q : ℝ × ℝ) :
      HasFDerivAt (fun x => c i * Complex.exp (Complex.I * (L i x : ℂ))) (d i q) q := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp q (L i).hasFDerivAt).const_mul
      Complex.I).cexp.const_mul (c i)
    simpa only [d, ContinuousLinearMap.comp_apply, Function.comp_apply, smul_smul,
      Complex.ofRealCLM_apply, mul_assoc] using h
  have hb (i : ι) (q : ℝ × ℝ) : ‖d i q‖ ≤ ‖c i‖ * ‖L i‖ := by
    dsimp only [d]
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using Complex.ofRealCLM.opNorm_comp_le (L i)
  have h0 : Summable (fun i => c i * Complex.exp (Complex.I * (L i 0 : ℂ))) := by
    simpa using hc.of_norm
  exact (hasFDerivAt_tsum hL hd hb h0 0).differentiableAt

private noncomputable def referenceQuadraticPhase
    (α : Fin 2 → Fin 4) (x : RGAnchoredPositionTuple 1) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 2, jetLabelSign (α i) •
    ((rgIntegerDisplacement (x.val i)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (rgIntegerDisplacement (x.val i)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem referenceQuadraticPhase_apply (α : Fin 2 → Fin 4)
    (x : RGAnchoredPositionTuple 1) (q : ℝ × ℝ) :
    referenceQuadraticPhase α x q = jetFourierDirection α (fun _ => q) x.val := by
  simp only [referenceQuadraticPhase, jetFourierDirection, sum_apply, smul_apply,
    add_apply, smul_eq_mul, momentumPairing]
  apply Finset.sum_congr rfl
  intro i _
  change jetLabelSign (α i) *
    (((rgIntegerDisplacement (x.val i)).1 * q.1) + ((rgIntegerDisplacement (x.val i)).2 * q.2)) = _
  ring

private theorem referenceQuadraticPhase_norm_le (α : Fin 2 → Fin 4)
    (x : RGAnchoredPositionTuple 1) :
    ‖referenceQuadraticPhase α x‖ ≤ 4 * jetPositionDiameter x.val := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  rw [referenceQuadraticPhase_apply, Real.norm_eq_abs]
  calc
    _ ≤ (∑ i : Fin 2, (|q.1| + |q.2|)) * jetPositionDiameter x.val :=
      jetFourierDirection_abs_le α (fun _ => q) x
    _ ≤ (4 * (jetPositionDiameter x.val : ℝ)) * ‖q‖ := by
      rw [Fin.sum_univ_two]
      have h₁ : |q.1| ≤ ‖q‖ := norm_fst_le q
      have h₂ : |q.2| ≤ ‖q‖ := norm_snd_le q
      nlinarith only [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
        (show 0 ≤ (jetPositionDiameter x.val : ℝ) from NNReal.coe_nonneg _)]

private theorem referenceQuadraticPhase_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    Summable (fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (fun i => (α i, m i)) x.val‖ * ‖referenceQuadraticPhase α x‖) := by
  let a (i : Fin 2) : JetLeg := (α i, m i)
  let C (x : RGAnchoredPositionTuple 1) : ℝ := ‖K.value 2 a x.val‖
  have hd : Summable (fun x : RGAnchoredPositionTuple 1 =>
      4 * (C x * (jetPositionDiameter x.val : ℝ) ^ 1)) :=
    (hK.diameter_moment_summable hκ hρ hs 0 a 1 (by norm_num)).mul_left 4
  change Summable (fun x : RGAnchoredPositionTuple 1 =>
    C x * ‖referenceQuadraticPhase α x‖)
  refine hd.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro x
  simpa only [pow_one, mul_left_comm] using
    mul_le_mul_of_nonneg_left (referenceQuadraticPhase_norm_le α x)
      (show 0 ≤ C x from norm_nonneg _)

private theorem referenceQuadraticMultiplier_differentiableAt
    (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => jetWordMultiplier α m (fun _ => q)) 0 := by
  let diag : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ × ℝ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have h := (jetWordMultiplier_contDiff α m).differentiable (by simp)
  exact h.differentiableAt.comp 0 diag.differentiableAt

private theorem referenceQuadraticTerm_differentiableAt
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      (∑' x : RGAnchoredPositionTuple 1, K.value 2 (fun i => (α i, m i)) x.val *
        Complex.exp (Complex.I * (referenceQuadraticPhase α x q : ℂ))) *
        jetWordMultiplier α m (fun _ => q)) 0 := by
  let a (i : Fin 2) : JetLeg := (α i, m i)
  let c (x : RGAnchoredPositionTuple 1) : ℂ := K.value 2 a x.val
  let L : RGAnchoredPositionTuple 1 → (ℝ × ℝ) →L[ℝ] ℝ := referenceQuadraticPhase α
  have hc : Summable (fun x => ‖c x‖) := hK.pinned_summable hκ.le hρ hs 0 a
  have hm : Summable (fun x => ‖c x‖ * ‖L x‖) :=
    referenceQuadraticPhase_summable hK hκ hρ hs α m
  have hf := referenceFourier_differentiableAt c L hc hm
  have hprod := DifferentiableAt.fun_mul hf (referenceQuadraticMultiplier_differentiableAt α m)
  exact hprod

/-- The same-flavor quadratic symbol of a finite jet kernel has a full
momentum derivative at the origin. The proof of Lemma 5.19 [`lem:all-order-reference-sampling`] uses its affine
Taylor polynomial in the next integration. The signed derivative labels
are included in the finite multiplier sum. -/
theorem JetKernel.FiniteAt.referenceQuadratic_differentiableAt
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (w : Fin 2) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)) 0 := by
  classical
  have h := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun m (_ : m ∈ Finset.univ) =>
      referenceQuadraticTerm_differentiableAt hK hκ hρ hs (jetQuadraticLabels w) m)
  simpa only [JetKernel.symbol, referenceQuadraticPhase_apply, jetFourierDirection,
    Complex.ofReal_sum, Complex.ofReal_mul] using h

/-- Subtraction is an exact equality of the two finite physical
symbols on the sampling plateau (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem criticalF54_trim_symbol_eq_sub
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell k).FiniteAt κ ρ s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius α q) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).symbol (n + 1) α q = K.symbol (n + 1) α q -
      (JetKernel.localize W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).symbol (n + 1) α q := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let L := JetKernel.localize W.fermiPoint (infraredScale D.shell k)
    (K.localReadout (infraredScale D.shell k))
  have hL : L.FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite _ _ _).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt _ _ _) κ ρ s
  have hsmall : W.radius < Real.pi / 2 := by
    have hv := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2
    linarith
  have hsub := jetF54_trim_subtraction D k W hK hκ hρ hs hR
  have he := hsub.symbolEquivalent_of_finiteAt W hsmall htrim
    (hK.add (hL.smul (-1)) hs.le) hκ.le hρ hs (n + 1) α q hq
  change (K.trim D.shell k).symbol (n + 1) α q = (K.add (L.smul (-1))).symbol (n + 1) α q at he
  rw [he, hK.symbol_add (hL.smul (-1)) hκ.le hρ hs, JetKernel.symbol_smul, neg_one_mul, sub_eq_add_neg]

/-- In the next canonical step the two charts subtract the same affine
quadratic jet in adapted coordinates. The normalization ratio is shared;
the input is the unrescaled paired quadratic symbol, and the output is
the corresponding symbol of the actual sampled restart (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalF54_normalizedTrim_quadratic_transport
    (D D' : AdaptedInfraredCutoffData) (k : ℕ)
    (W W' : RenormalizedQuasiparticleInteraction)
    {U : JetKernel W.fermiPoint} {U' : JetKernel W'.fermiPoint}
    (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (ζ : ℂ) (w : Fin 2)
    {κ ρ s s' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (hs' : 0 < s')
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    (hR' : W'.radius ≤ jetEnlargedSamplingRadius D' k)
    (hU : (U.normalize ζ).FiniteAt κ ρ s) (hU' : (U'.normalize ζ).FiniteAt κ ρ s')
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((U.normalize ζ).trim D.shell k).FiniteAt κ ρ s)
    (htrim' : letI : JetSamplingKernel := jetF54SamplingKernel D'
      ((U'.normalize ζ).trim D'.shell k).FiniteAt κ ρ s')
    (hgerm : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        U'.symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (q : ℝ × ℝ) (hq : momentumNorm q ≤ W.radius) (hq' : momentumNorm (T q) ≤ W'.radius)
    (he : U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      U'.symbol 1 (jetQuadraticLabels w) (fun _ => T q)) :
    (letI : JetSamplingKernel := jetF54SamplingKernel D
     ((U.normalize ζ).trim D.shell k).symbol 1 (jetQuadraticLabels w) (fun _ => q)) =
    (letI : JetSamplingKernel := jetF54SamplingKernel D'
     ((U'.normalize ζ).trim D'.shell k).symbol 1 (jetQuadraticLabels w) (fun _ => T q)) := by
  rw [criticalF54_trim_symbol_eq_sub D k W hU hκ hρ hs hR htrim 0 _ _
      (jetPhysicalCarrier_quadratic w q hq),
    criticalF54_trim_symbol_eq_sub D' k W' hU' hκ hρ hs' hR' htrim' 0 _ _
      (jetPhysicalCarrier_quadratic w (T q) hq')]
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hg : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ),
      (U.normalize ζ).symbol 1 (jetQuadraticLabels w) (fun _ => u) =
        (U'.normalize ζ).symbol 1 (jetQuadraticLabels w) (fun _ => T u) := by
    filter_upwards [hgerm] with u hu
    rw [JetKernel.symbol_normalize, JetKernel.symbol_normalize, hu]
  have ht : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
  have ht' : 0 < infraredScale D'.shell k := div_pos D'.shell.dStar.property (by positivity)
  rw [criticalReferenceLocalizedQuadratic_move_of_symbol_germ (U.normalize ζ)
    (U'.normalize ζ) ht.ne' ht'.ne' T w hg
    (hU'.referenceQuadratic_differentiableAt hκ hρ hs' w) q,
    JetKernel.symbol_normalize, JetKernel.symbol_normalize, he]

/-- The quartic restart subtracts the constant symbol at the origin.
A common field ratio preserves the determinant factor on the complete
pair of signed quartic symbols (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalF54_normalizedTrim_quartic_transport
    (D D' : AdaptedInfraredCutoffData) (k : ℕ)
    (W W' : RenormalizedQuasiparticleInteraction)
    {U : JetKernel W.fermiPoint} {U' : JetKernel W'.fermiPoint}
    (ζ c : ℂ)
    {κ ρ s s' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (hs' : 0 < s')
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    (hR' : W'.radius ≤ jetEnlargedSamplingRadius D' k)
    (hU : (U.normalize ζ).FiniteAt κ ρ s) (hU' : (U'.normalize ζ).FiniteAt κ ρ s')
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((U.normalize ζ).trim D.shell k).FiniteAt κ ρ s)
    (htrim' : letI : JetSamplingKernel := jetF54SamplingKernel D'
      ((U'.normalize ζ).trim D'.shell k).FiniteAt κ ρ s')
    (q q' : Fin 4 → ℝ × ℝ)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius id q)
    (hq' : JetPhysicalCarrier W'.fermiPoint W'.radius id q')
    (h₀ : U.symbol 3 id 0 = c * U'.symbol 3 id 0)
    (he : U.symbol 3 id q = c * U'.symbol 3 id q') :
    (letI : JetSamplingKernel := jetF54SamplingKernel D
     ((U.normalize ζ).trim D.shell k).symbol 3 id q) =
    c * (letI : JetSamplingKernel := jetF54SamplingKernel D'
       ((U'.normalize ζ).trim D'.shell k).symbol 3 id q') := by
  rw [criticalF54_trim_symbol_eq_sub D k W hU hκ hρ hs hR htrim 2 id q hq,
    criticalF54_trim_symbol_eq_sub D' k W' hU' hκ hρ hs' hR' htrim' 2 id q' hq',
    JetKernel.localize_quartic_symbol, JetKernel.localize_quartic_symbol]
  change (U.normalize ζ).symbol 3 id q - (U.normalize ζ).symbol 3 id 0 =
    c * ((U'.normalize ζ).symbol 3 id q' - (U'.normalize ζ).symbol 3 id 0)
  simp only [JetKernel.symbol_normalize, he, h₀]
  ring

/-- Transport the actual scalar readout from a quadratic germ in
the base chart. A common Dirac slope in the base chart suffices, because
the chart map transports the linear dispersion itself (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalReferenceScalarReadout_eq_of_transported_germ
    (D D' : AdaptedInfraredCutoffData) (j : ℕ)
    (U : JetKernel D.shell.p) (U' : JetKernel D'.shell.p) (z : ℝ)
    (hD : HasFDerivAt (fun q : ℝ × ℝ => U'.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      ((z : ℂ) • D'.shell.differential 0) 0)
    (h : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
        U'.symbol 1 (jetQuadraticLabels 0) (fun _ => D'.A.symm (D.A q))) :
    criticalReferenceScalarReadout D j U = criticalReferenceScalarReadout D' j U' := by
  let T := D.A.trans D'.A.symm
  let f' := fun q : ℝ × ℝ => U'.symbol 1 (jetQuadraticLabels 0) (fun _ => q)
  let L' := (z : ℂ) • D'.shell.differential 0
  have h₁ : ∀ q, linearDispersion D'.shell 0 (T q) = linearDispersion D.shell 0 q := by
    intro q
    rw [linearDispersion_eq_referenceIsotropicDirac, linearDispersion_eq_referenceIsotropicDirac]
    change referenceIsotropicDirac 0 (D'.A (D'.A.symm (D.A q))) = _
    rw [D'.A.apply_symm_apply]
  have hD' : HasFDerivAt f' L' (T 0) := by simpa only [map_zero] using hD
  have hT : HasFDerivAt (fun q : ℝ × ℝ => U.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (L'.comp T.toContinuousLinearMap) 0 :=
    (hD'.comp 0 T.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq h
  let e := jetMomentumBasis 0
  have hg : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hs₁ : (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 =
      (z : ℂ) * linearDispersion D.shell 0 e := by
    have ht := hT.comp_hasDerivAt_of_eq 0 hg (zero_smul ℝ e).symm
    change deriv (fun t : ℝ => U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • e)) 0 = _
    rw [show deriv (fun t : ℝ => U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • e)) 0 =
      (L'.comp T.toContinuousLinearMap) e from ht.deriv]
    change (z : ℂ) * linearDispersion D'.shell 0 (T e) = _
    rw [h₁]
  have hs₂ : (U'.localReadout (infraredScale D'.shell (j + 1))).slope 0 0 =
      (z : ℂ) * linearDispersion D'.shell 0 e := by
    have ht := hD.comp_hasDerivAt_of_eq 0 hg (zero_smul ℝ e).symm
    exact ht.deriv
  rw [criticalReferenceScalarReadout_eq_of_scalarJet D j U z hs₁,
    criticalReferenceScalarReadout_eq_of_scalarJet D' j U' z hs₂]

/-- The cutoffs used in the moving S2 family share their engineering
scale and radial profile. This is the hypothesis of the signed Wick
comparison in the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`] on the actual chart ties. -/
theorem criticalMovingReferenceCharts_scale_profile
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (y y' : DressedSourceParameter F.s₀.val F.bStar) :
    (D y).shell.dStar = (D y').shell.dStar ∧ (D y).shell.chi = (D y').shell.chi := by
  refine ⟨(hchart y).1.trans (hchart y').1.symm, ?_⟩
  funext q
  exact ((hchart y).2.2.2.2.2 q).trans ((hchart y').2.2.2.2.2 q).symm

/-- The actual linear matching shell and all absorbed reference shells
have identical multiplier values at corresponding moving momenta,
with the same prescribed scalar history (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalMovingReferenceShell_transport
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (y y' : DressedSourceParameter F.s₀.val F.bStar)
    (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    let S (P : AdaptedInfraredCutoffData) := criticalCausalShells (criticalHalfCutoff P)
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) true)
      z (criticalCumulativeNormalization z) true
    S (D y) j w q = S (D y') j w ((D y').A.symm ((D y).A q)) := by
  intro S
  obtain ⟨hs, hχ⟩ := criticalMovingReferenceCharts_scale_profile F D hchart y y'
  let u := (D y').A.symm ((D y).A q)
  have hA : (D y').A u = (D y).A q := (D y').A.apply_symm_apply _
  have he (k : ℕ) : infraredScale (D y).shell k = infraredScale (D y').shell k := by
    unfold infraredScale
    rw [hs]
  have hc (k : ℕ) : adaptedInfraredCutoff (D y') k u = adaptedInfraredCutoff (D y) k q := by
    rw [adaptedInfraredCutoff, adaptedInfraredCutoff, map_smul, map_smul, hA, he, hχ]
  change S (D y) j w q = S (D y') j w u
  dsimp only [S]
  rw [criticalCausalShells_eq_outer (D y) _ _ hz rfl,
    criticalCausalShells_eq_outer (D y') _ _ hz rfl]
  simp only [jetWickAdaptedRunningMultiplier, ite_true, adaptedInfraredShellCutoff,
    linearDispersion_eq_referenceIsotropicDirac, hA, hc]

private noncomputable def referenceRestartSamplingChart (D : AdaptedInfraredCutoffData)
    (k : ℕ) : RenormalizedQuasiparticleInteraction where
  lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, by intros; simp, by intros; simp⟩
  balanced := by intros; rfl
  fermiPoint := D.shell.p
  radius := jetEnlargedSamplingRadius D k
  radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).1
  separated := by
    intro w w' h
    fin_cases w <;> fin_cases w'
    · exact (h rfl).elim
    · exact jetEnlargedSamplingRadius_separated D k
    · rw [momentumTorusDistance_comm]
      exact jetEnlargedSamplingRadius_separated D k
    · exact (h rfl).elim

/-- Subtraction on the actual adapted momentum region, including
the shell boundary. The auxiliary circular carrier uses the proved
chart and separation margins of the same physical dispersion. -/
theorem criticalF54_trim_symbol_eq_sub_adapted
    (D : AdaptedInfraredCutoffData) (k : ℕ) {K : JetKernel D.shell.p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell k).FiniteAt κ ρ s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D k α q) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).symbol (n + 1) α q = K.symbol (n + 1) α q -
      (JetKernel.localize D.shell.p (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).symbol (n + 1) α q := by
  let W := referenceRestartSamplingChart D k
  have hq' : JetPhysicalCarrier W.fermiPoint W.radius α q := by
    refine ⟨?_, hq.2⟩
    intro i
    let z : ℂ := ⟨(q i).1, (q i).2⟩
    have hz : z ∈ jetAdaptedLowRegion D k := hq.1 i
    have h := jetAdaptedLowRegion_subset_enlargedBall D k hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    simpa only [W, referenceRestartSamplingChart, z, ← jetKernelOneStep_momentumNorm] using h
  exact criticalF54_trim_symbol_eq_sub D k W hK hκ hρ hs le_rfl htrim n α q hq'

/-- The pinned Fourier symbol of a normal signed series is the sum
of the individual symbols. Absolute convergence is joint in the
datum and the relative positions (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.symbol_tsum_of_sum_normAt_lt_top
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (JetKernel.tsum K).symbol (n + 1) α q = ∑' i, (K i).symbol (n + 1) α q := by
  let F (m : Fin (n + 2) → JetMultiIndex) (i : I) (x : RGAnchoredPositionTuple (n + 1)) :=
    (K i).value (n + 2) (fun j => (α j, m j)) x.val * jetSymbolPhase α q x.val
  have h (m : Fin (n + 2) → JetMultiIndex) : Summable (Function.uncurry (F m)) := by
    apply Summable.of_norm
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n
      (fun j => (α j, m j))).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro ix
    have hphase : ‖jetSymbolPhase α q ix.2.val‖ = 1 := by
      unfold jetSymbolPhase
      rw [Complex.norm_exp]
      have him : (∑ i, (jetLabelSign (α i) : ℂ) *
          (momentumPairing (q i) (rgIntegerDisplacement (ix.2.val i)) : ℂ)).im = 0 := by
        simp
      simp [Complex.mul_re, him]
    simp only [Function.uncurry, F, norm_mul, hphase, mul_one]
    have hw : 1 ≤ jetPositionWeight κ s ix.2.val :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_right (norm_nonneg ((K ix.1).value (n + 2)
      (fun j => (α j, m j)) ix.2.val)) hw
  change (∑ m, (∑' x : RGAnchoredPositionTuple (n + 1),
      (∑' i, (K i).value (n + 2) (fun j => (α j, m j)) x.val) *
        jetSymbolPhase α q x.val) * jetWordMultiplier α m q) =
    ∑' i, ∑ m, (∑' x, F m i x) * jetWordMultiplier α m q
  have hp (m : Fin (n + 2) → JetMultiIndex) :
      Summable (fun i : I => (∑' x, F m i x) * jetWordMultiplier α m q) := by
    have hm : Summable (fun i : I => ∑' x, F m i x) := (h m).prod
    exact hm.mul_right _
  rw [Summable.tsum_finsetSum (fun m _ => hp m)]
  apply Finset.sum_congr rfl
  intro m _
  rw [tsum_mul_right]
  congr 1
  refine (tsum_congr fun x => ?_).trans (h m).tsum_comm
  exact tsum_mul_right.symm

/-- The actual canonical shell comparison reduces to the matched
signed self-contraction and branching data. The two normal sums may
have different norm parameters. The carry is included once, and the
branch factors are the original (1/r!) on both sides (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem jetCanonicalIntegration_symbol_transport_of_data
    {p p' : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (g' : ℕ → JetKernelOneStepPairingData p')
    (j : ℕ) (V : JetKernel p) (V' : JetKernel p')
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q q' : Fin (n + 2) → ℝ × ℝ)
    (c : ℂ) (hV : V.symbol (n + 1) α q = c * V'.symbol (n + 1) α q')
    (hself : ∀ i : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf (g j) i V).symbol (n + 1) α q =
        c * (JetKernel.oneStepCanonicalSelf (g' j) i V').symbol (n + 1) α q')
    (hbranch : ∀ r (i : JetKernelOneStepColorDatum (r + 2)),
      (JetKernel.oneStepColorContraction (g j) (r + 2) i (fun _ => V)).symbol (n + 1) α q =
        c * (JetKernel.oneStepColorContraction (g' j) (r + 2) i (fun _ => V')).symbol
          (n + 1) α q')
    {κ ρ s κ' ρ' s' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hs : 0 < s) (hs' : 0 < s') (hF : V.FiniteAt κ ρ s) (hF' : V'.FiniteAt κ' ρ' s')
    (hS : (∑' i, (JetKernel.oneStepCanonicalSelf (g j) i V).normAt κ ρ s) < ⊤)
    (hS' : (∑' i, (JetKernel.oneStepCanonicalSelf (g' j) i V').normAt κ' ρ' s') < ⊤)
    (hB : (∑' (r : ℕ) (i : JetKernelOneStepColorDatum (r + 2)),
      ((JetKernel.oneStepColorContraction (g j) (r + 2) i (fun _ => V)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normAt κ ρ s) < ⊤)
    (hB' : (∑' (r : ℕ) (i : JetKernelOneStepColorDatum (r + 2)),
      ((JetKernel.oneStepColorContraction (g' j) (r + 2) i (fun _ => V')).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normAt κ' ρ' s') < ⊤) :
    ((jetKernelCanonicalIntegration g).integration j V).symbol (n + 1) α q =
      c * ((jetKernelCanonicalIntegration g').integration j V').symbol (n + 1) α q' := by
  let S := fun i : JetKernelOneStepCanonicalSelfIndex => JetKernel.oneStepCanonicalSelf (g j) i V
  let S' := fun i : JetKernelOneStepCanonicalSelfIndex => JetKernel.oneStepCanonicalSelf (g' j) i V'
  let B := fun r (i : JetKernelOneStepColorDatum (r + 2)) =>
    (JetKernel.oneStepColorContraction (g j) (r + 2) i (fun _ => V)).smul
      ((Nat.factorial (r + 2) : ℂ)⁻¹)
  let B' := fun r (i : JetKernelOneStepColorDatum (r + 2)) =>
    (JetKernel.oneStepColorContraction (g' j) (r + 2) i (fun _ => V')).smul
      ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hSn : (JetKernel.tsum S).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le S κ ρ s).trans_lt hS
  have hSn' : (JetKernel.tsum S').FiniteAt κ' ρ' s' :=
    (JetKernel.tsum_normAt_le S' κ' ρ' s').trans_lt hS'
  have hBn : (∑' r : ℕ, (JetKernel.tsum (B r)).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B r) κ ρ s)).trans_lt hB
  have hBn' : (∑' r : ℕ, (JetKernel.tsum (B' r)).normAt κ' ρ' s') < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B' r) κ' ρ' s')).trans_lt hB'
  have hSsym : (JetKernel.tsum S).symbol (n + 1) α q =
      c * (JetKernel.tsum S').symbol (n + 1) α q' := by
    rw [JetKernel.symbol_tsum_of_sum_normAt_lt_top S hκ hρ hs hS,
      JetKernel.symbol_tsum_of_sum_normAt_lt_top S' hκ' hρ' hs' hS', ← tsum_mul_left]
    exact tsum_congr hself
  have hb (r : ℕ) : (JetKernel.tsum (B r)).symbol (n + 1) α q =
      c * (JetKernel.tsum (B' r)).symbol (n + 1) α q' := by
    rw [JetKernel.symbol_tsum_of_sum_normAt_lt_top (B r) hκ hρ hs
      ((ENNReal.le_tsum r).trans_lt hB),
      JetKernel.symbol_tsum_of_sum_normAt_lt_top (B' r) hκ' hρ' hs'
      ((ENNReal.le_tsum r).trans_lt hB'), ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [B, B', JetKernel.symbol_smul, hbranch]
    ring
  have hBsym : (JetKernel.tsum fun r => JetKernel.tsum (B r)).symbol (n + 1) α q =
      c * (JetKernel.tsum fun r => JetKernel.tsum (B' r)).symbol (n + 1) α q' := by
    rw [JetKernel.symbol_tsum_of_sum_normAt_lt_top _ hκ hρ hs hBn,
      JetKernel.symbol_tsum_of_sum_normAt_lt_top _ hκ' hρ' hs' hBn', ← tsum_mul_left]
    exact tsum_congr hb
  change ((V.add (JetKernel.tsum S)).add
      (JetKernel.tsum fun r => JetKernel.tsum (B r))).symbol (n + 1) α q =
    c * ((V'.add (JetKernel.tsum S')).add
      (JetKernel.tsum fun r => JetKernel.tsum (B' r))).symbol (n + 1) α q'
  have hBF : (JetKernel.tsum fun r => JetKernel.tsum (B r)).FiniteAt κ ρ s :=
    (JetKernel.tsum_normAt_le _ κ ρ s).trans_lt hBn
  have hBF' : (JetKernel.tsum fun r => JetKernel.tsum (B' r)).FiniteAt κ' ρ' s' :=
    (JetKernel.tsum_normAt_le _ κ' ρ' s').trans_lt hBn'
  rw [(hF.add hSn hs.le).symbol_add hBF hκ hρ hs, hF.symbol_add hSn hκ hρ hs,
    (hF'.add hSn' hs'.le).symbol_add hBF' hκ' hρ' hs',
    hF'.symbol_add hSn' hκ' hρ' hs', hV, hSsym, hBsym]
  ring

/-- The determinant factor through the actual normalized beta follows
from transporting the signed pre-trim symbols along the base causal
history (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). Only the base chart requires a common
quadratic slope witness. -/
theorem normalizedPureReferenceBeta_determinant_scaling_of_pretrimSymbols
    (D D' : AdaptedInfraredCutoffData) (u : ℝ)
    (hsymbols :
      let Δ := |D.A.toLinearEquiv.toLinearMap.det|
      let Δ' := |D'.A.toLinearEquiv.toLinearMap.det|
      let l := fun _ : ℕ => Δ * u
      let l' := fun _ : ℕ => Δ' * u
      let R' := criticalCausalNormalization (criticalCanonicalNormalizationJet D' l')
      ∀ j : ℕ,
        let U := criticalCanonicalReferenceUnrescaled D l R'.z j
        let U' := criticalCanonicalReferenceUnrescaled D' l' R'.z j
        (∃ z : ℝ, HasFDerivAt
          (fun q : ℝ × ℝ => U'.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
          ((z : ℂ) • D'.shell.differential 0) 0) ∧
        (∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
          U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) =
            U'.symbol 1 (jetQuadraticLabels 0) (fun _ => D'.A.symm (D.A q))) ∧
        U.symbol 3 id 0 = ((Δ / Δ' : ℝ) : ℂ) * U'.symbol 3 id 0) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let Δ' := |D'.A.toLinearEquiv.toLinearMap.det|
    normalizedPureReferenceBeta D (fun _ => Δ * u) =
      fun j => Δ * (normalizedPureReferenceBeta D' (fun _ => Δ' * u) j / Δ') := by
  apply normalizedPureReferenceBeta_determinant_scaling_of_base_readouts
  dsimp only
  intro j
  obtain ⟨⟨z, hz⟩, hg, h4⟩ := hsymbols j
  refine ⟨criticalReferenceScalarReadout_eq_of_transported_germ D D' j _ _ z hz hg, ?_⟩
  refine (congrArg Complex.re h4).trans ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end TiltedIsing.Impl.RG
