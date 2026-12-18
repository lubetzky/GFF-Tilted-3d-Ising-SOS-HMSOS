-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingFourier
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeedSymbol
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import Mathlib.Tactic

/-! # Momentum conservation for a sampled C.3 leaf of arbitrary degree -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The pinned lattice test determines the actual Fourier momentum at
the integrated root as the negative sum of the tail momenta. The
input label at the pinned slot contributes phase one. -/
theorem packet7C3_pinnedSample_fourier_replaceRoot
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let Q : Fin (n+1) → ℝ × ℝ := Fin.cons (-(∑ i : Fin n, q i.succ)) (fun i => q i.succ)
    let F (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable F ∧ (∑' y, F y) =
      (∏ i, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (Q i)) *
        ∫ᵛ u, (∏ i, o4WardSamplingPhase (Q i) (u i))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro k Q F
  have hQ (i : Fin n) : Q i.succ = q i.succ := Fin.cons_succ _ _ _
  have hsum : ∑ i, Q i = 0 := by
    simp only [Fin.sum_univ_succ, hQ, Q, Fin.cons_zero, neg_add_cancel]
  have hq' (i : Fin n) : ‖Q i.succ‖ ≤ Real.pi := hQ i ▸ hq i
  have h := o4Ward_f54Sampling_pinned_fourier_filter_of_tail D j n Q hq' hsum μ hpin
  have htest (y : RGAnchoredPositionTuple n) :
      (∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (y.val i))) =
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
    have hy : y.val 0 = 0 := y.property
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hy]
    simp only [hQ, o4WardSamplingPhase, rgIntegerDisplacement, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero, momentumPairing, mul_zero, add_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul]
  simpa only [F, k, htest] using h

/-- A nonzero reciprocal total momentum forces the root reconstructed
by the anchored sample outside the root cutoff. The test then vanishes
even for arbitrarily many legs (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem packet7C3_pinnedSample_fourier_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D j)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hzero : (∑ i, q i) ≠ 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let F (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable F ∧ (∑' y, F y) = 0 := by
  intro k F
  let d := jetEnlargedSamplingRadius D j
  obtain ⟨hd,hmargin⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : d ≤ Real.pi := by dsimp only [d]; linarith
  obtain ⟨hF,hSum⟩ := packet7C3_pinnedSample_fourier_replaceRoot D j n q
    (fun i => (hq i.succ).trans hπ) μ hpin
  refine ⟨hF,hSum.trans ?_⟩
  let Q : Fin (n+1) → ℝ × ℝ := Fin.cons (-(∑ i : Fin n, q i.succ)) (fun i => q i.succ)
  have hCut : jetCircularSamplingCutoff d (Q 0) = 0 := by
    by_contra hne
    have hs := infraredExternalCutoffProfile_support
      (show d⁻¹ • Q 0 ∈ Function.support (fun v => (infraredExternalCutoffProfile v : ℂ)) from hne)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)] at hs
    have hb : ‖Q 0‖ ≤ 2*d := by
      simpa only [mul_comm 2 d] using (inv_mul_le_iff₀ hd).mp hs
    apply hzero (reciprocalMomentum_eq_zero_of_norm_lt hrec ?_)
    rw [Fin.sum_univ_succ]
    exact (norm_add_le _ _).trans_lt (by
      have ht : ‖∑ i : Fin n, q i.succ‖ ≤ 2*d := by
        simpa only [Q, Fin.cons_zero, norm_neg] using hb
      have h0 := hq 0
      dsimp only [d] at *
      linarith)
  change (∏ i, jetCircularSamplingCutoff d (Q i)) * _ = 0
  rw [Fin.prod_univ_succ, hCut, zero_mul, zero_mul]

private theorem permutedSample_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hzero : (∑ i, q i) ≠ 0)
    (π : Equiv.Perm (Fin (n+1)))
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let R (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ (y.val ∘ π) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable R ∧ (∑' y, R y) = 0 := by
  intro k R
  let e := jetRelativePermute π
  let A (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
    ∏ i, o4WardSamplingPhase (q (π i)) (rgIntegerDisplacement (y.val i))
  have hp : (∑ i, q (π i)) = ∑ i, q i := Equiv.sum_comp π q
  have hR (y : RGAnchoredPositionTuple n) : A (e y) = R y := by
    have hshift : (e y).val = fun i => (y.val ∘ π) i + (-(y.val (π 0))) := by
      funext i
      simp [e, jetRelativePermute, sub_eq_add_neg]
    simp only [A, R, hshift, referencePlanar_sampledValue_translate,
      referencePlanar_rgIntegerDisplacement_add]
    simp_rw [add_comm _ (rgIntegerDisplacement (-(y.val (π 0))))]
    have hchar : o4WardSamplingPhase (∑ i, q i) (rgIntegerDisplacement (-(y.val (π 0)))) = 1 :=
      infraredReciprocal_character_eq_one hrec (-(y.val (π 0)))
    rw [o4WardSamplingPhase_prod_translate, hp, hchar, one_mul]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp π (fun i => o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))]
  have hA := packet7C3_pinnedSample_fourier_zero_of_nonzeroReciprocal D 0 n (q ∘ π)
    (fun i => hq (π i)) (hp ▸ hrec) (hp ▸ hzero) μ hpin
  rw [← show A ∘ e = R from funext hR]
  exact ⟨e.summable_iff.mpr hA.1, (e.tsum_eq A).trans hA.2⟩

/-- The ordered endpoint has exact momentum support when its
complete words conserve each flavour. The proof applies in all degrees
because the continuous root integral eliminates the nonzero reciprocal
sector before any contracted order is summed. -/
theorem packet7C3_pretrimEndpoint_exactMomentumSupport_of_flavorNeutral
    (D : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hfin : ∀ n b, IsFiniteMeasure (referencePlanar_endpointMarks ν n b).variation)
    (hpin : ∀ n b, ∀ᵐ u ∂(referencePlanar_endpointMarks ν n b).variation, u 0 = 0)
    (hNeutral : (o4PretrimEndpoint D ν).ReferenceFlavorNeutral) :
    (o4PretrimEndpoint D ν).ExactMomentumSupport (jetEnlargedSamplingRadius D 0) := by
  classical
  intro n α q hcarrier hs
  by_contra hzero
  have hflavor : ∑ i, referenceFlavorCharge (α i) = 0 := by
    by_contra h
    exact hs (hNeutral.symbol_eq_zero α q h)
  let p := D.shell.p
  let Q (i : Fin (n+1)) := jetLabelSign (α i) • q i
  have hcharge := referenceWordMomentum_eq_zero_of_flavorNeutral p
    (fun i => (α i, JetMultiIndex.zero)) hflavor
  have htotal : (∑ i, infraredPhysicalMomenta p α q i) = ∑ i, Q i := by
    have hsplit (i : Fin (n+1)) : infraredPhysicalMomenta p α q i =
        infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))) + Q i := by
      by_cases h : (α i).val % 2 = 0 <;>
        simp [infraredPhysicalMomenta, infraredSignedMomentum, Q, jetLabelSign, h, add_comm]
    simp only [hsplit, Finset.sum_add_distrib]
    change jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + _ = _
    rw [hcharge, zero_add]
  have hrec : InfraredReciprocalMomentum (∑ i, Q i) := htotal ▸ hcarrier.2
  have hnonzero : (∑ i, Q i) ≠ 0 := htotal ▸ hzero
  have hQ (i : Fin (n+1)) : ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0 := by
    have hn : ‖Q i‖ = ‖q i‖ := by
      dsimp only [Q, jetLabelSign]
      split <;> simp
    rw [hn]
    exact (norm_le_referenceMomentumNorm _).trans (hcarrier.1 i)
  have hdegree : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels α := by
    by_contra h
    apply hs
    unfold JetKernel.symbol
    have hv (m : Fin (n+1) → JetMultiIndex) (y : RGAnchoredPositionTuple n) :
        (o4PretrimEndpoint D ν).value (n+1) (fun i => (α i,m i)) y.val = 0 :=
      (o4PretrimEndpoint D ν).support _ _ h _
    simp only [hv, zero_mul, tsum_zero, Finset.sum_const_zero]
  let k := (jetF54SamplingKernel D).kernel D.shell 0
  let μ := referencePlanar_endpointMarks ν
  let R (π : Equiv.Perm (Fin (n+1))) (y : RGAnchoredPositionTuple n) :=
    referencePlanar_sampledValue k (μ n (α ∘ π)) (y.val ∘ π) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (y.val i))
  have hR (π : Equiv.Perm (Fin (n+1))) : Summable (R π) ∧ (∑' y, R π y) = 0 := by
    let finite := hfin n (α ∘ π)
    exact permutedSample_zero_of_nonzeroReciprocal D n Q hQ hrec hnonzero π
      (μ n (α ∘ π)) (hpin _ _)
  have hvalue (m : Fin (n+1) → JetMultiIndex) (y : RGAnchoredPositionTuple n) :=
    (o4PretrimEndpoint_value_eq_projected_of_neutral D ν n (fun i => (α i, m i)) y.val
      hdegree hcharge).trans (s5_projectedSample_zeroDerivative D ν n α m y.val)
  apply hs
  rw [JetKernel.symbol, Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one,
      hvalue, ite_true]
    have h (y : RGAnchoredPositionTuple n) :
        (∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) *
          referencePlanar_sampledValue k (μ n (α ∘ π)) (y.val ∘ π)) * jetSymbolPhase α q y.val =
        ∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) * R π y := by
      rw [s5_signedPhase_product, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    calc
      _ = ∑' y : RGAnchoredPositionTuple n, ∑ π, (π.sign : ℂ) * R π y :=
        tsum_congr fun y => by simpa only [jetSymbolPhase, k, μ] using h y
      _ = 0 := by
        rw [Summable.tsum_finsetSum (fun π _ => (hR π).1.mul_left (π.sign : ℂ))]
        simp only [tsum_mul_left, (hR _).2, mul_zero, Finset.sum_const_zero]
  · intro m _ hm
    simp only [hvalue, ite_eq_right hm, zero_mul, tsum_zero]
  · simp

/-- The actual normalized and trimmed C.3 seed inherits the reciprocal
support of the pinned endpoint on the plateau. The finiteness
premises are the weighted endpoint bounds used in the reference flow. -/
theorem packet7C3SampledOrdinarySeed_exactMomentumSupport_of_flavorNeutral
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let N := packet7C3OrdinaryPhysicalCoefficients G ν
    let K := o4PretrimEndpoint G N
    (∀ n b, IsFiniteMeasure (referencePlanar_endpointMarks N n b).variation) →
    (∀ n b, ∀ᵐ u ∂(referencePlanar_endpointMarks N n b).variation, u 0 = 0) →
    K.ReferenceFlavorNeutral →
    (K.normalize ζ).FiniteAt κ ρ (infraredScale G.shell 0) →
    (packet7C3SampledOrdinarySeed G ν ζ).FiniteAt κ ρ (infraredScale G.shell 0) →
    (packet7C3SampledOrdinarySeed G ν ζ).ExactMomentumSupport
      (jetEnlargedSamplingRadius G 0) := by
  intro N K hfin hpin hNeutral hK hSeed
  have hSupport := (packet7C3_pretrimEndpoint_exactMomentumSupport_of_flavorNeutral G N
    hfin hpin hNeutral).normalize ζ
  rw [packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint] at hSeed ⊢
  exact hSupport.sampledTrim_of_finiteAt G 0 hκ hρ hK hSeed

end TiltedIsing.Impl.Reference
