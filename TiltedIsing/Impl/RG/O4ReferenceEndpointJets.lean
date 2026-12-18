-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceEndpointPhase
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingFourier
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Signed S5 endpoint jets at the plateau -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The signed continuum Fourier coefficient in the shell-zero quasi-momentum
coordinates. White legs carry the opposite angular momentum (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def o4ContinuumEndpointSymbol
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ) : ℂ :=
  ∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) *
    ∫ᵛ u, (∏ i, o4WardSamplingPhase (jetLabelSign (α (π i)) • q (π i)) (u i))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referencePlanar_endpointMarks ν n (α ∘ π)]

private theorem s5_signedPhase_product {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) :
    jetSymbolPhase α q x =
      ∏ i, o4WardSamplingPhase (jetLabelSign (α i) • q i) (rgIntegerDisplacement (x i)) := by
  rw [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold o4WardSamplingPhase momentumPairing
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2
  rw [← Complex.ofReal_mul]
  congr 1
  ring

private theorem s5_permutedSample_plateau
    (D : AdaptedInfraredCutoffData) (n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : ∑ i, q i = 0)
    (π : Equiv.Perm (Fin (n+1)))
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let R (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ (y.val ∘ π) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable R ∧ (∑' y, R y) =
      ∫ᵛ u, (∏ i, o4WardSamplingPhase (q (π i)) (u i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro k R
  let e := jetRelativePermute π
  let A (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k μ y.val *
    ∏ i, o4WardSamplingPhase (q (π i)) (rgIntegerDisplacement (y.val i))
  have hp : ∑ i, q (π i) = 0 := (Equiv.sum_comp π q).trans hzero
  have hR (y : RGAnchoredPositionTuple n) : A (e y) = R y := by
    have hshift : (e y).val = fun i => (y.val ∘ π) i + (-(y.val (π 0))) := by
      funext i
      simp [e, jetRelativePermute, sub_eq_add_neg]
    simp only [A, R, hshift, referencePlanar_sampledValue_translate,
      referencePlanar_rgIntegerDisplacement_add]
    simp_rw [add_comm _ (rgIntegerDisplacement (-(y.val (π 0))))]
    rw [o4WardSamplingPhase_prod_translate, hp,
      show o4WardSamplingPhase 0 (rgIntegerDisplacement (-(y.val (π 0)))) = 1 by
        simp [o4WardSamplingPhase, momentumPairing], one_mul]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp π (fun i => o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))]
  have hA := o4Ward_f54Sampling_pinned_fourier D 0 n (q ∘ π) (fun i => hq (π i)) hp μ hpin
  rw [← show A ∘ e = R from funext hR]
  exact ⟨e.summable_iff.mpr hA.1, (e.tsum_eq A).trans hA.2⟩

private theorem s5_projectedSample_zeroDerivative
    (D : AdaptedInfraredCutoffData)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+1) → Fin 4) (m : Fin (n+1) → JetMultiIndex)
    (x : Fin (n+1) → ℤ × ℤ) :
    referencePlanar_projectedSampledAmplitude ((jetF54SamplingKernel D).kernel D.shell 0)
      (referencePlanar_endpointMarks ν) n (fun i => (α i, m i)) x =
      if m = (fun _ => JetMultiIndex.zero) then
        ∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) *
          referencePlanar_sampledValue ((jetF54SamplingKernel D).kernel D.shell 0)
            (referencePlanar_endpointMarks ν n (α ∘ π)) (x ∘ π)
      else 0 := by
  classical
  unfold referencePlanar_projectedSampledAmplitude
  split_ifs with hm
  · subst m
    have hf : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
    simp only [forall_const, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    field_simp
    rfl
  · have hm' (π : Equiv.Perm (Fin (n+1))) :
        ¬ ∀ i, m (π i) = JetMultiIndex.zero := by
      intro hp
      exact hm (funext fun i => by simpa only [π.apply_symm_apply] using hp (π.symm i))
    simp only [hm', ite_false, mul_zero, Finset.sum_const_zero]

variable (D : AdaptedInfraredCutoffData)
  (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The full signed plateau identity for a neutral retained word of the
corrected S5 endpoint, for finite pinned continuum measures. -/
theorem o4PretrimEndpoint_symbol_eq_of_finitePinned
    (n : ℕ) (α : Fin (n+1) → Fin 4)
    (hdegree : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels α)
    (hcharge : jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0)
    (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0)
    (hzero : jetQuasiMomentum α q = 0)
    (hfin : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks ν n b).variation)
    (hpin : ∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks ν n b).variation, u 0 = 0) :
    (o4PretrimEndpoint D ν).symbol n α q = o4ContinuumEndpointSymbol ν n α q := by
  classical
  let k := (jetF54SamplingKernel D).kernel D.shell 0
  let μ := referencePlanar_endpointMarks ν
  let Q (i : Fin (n+1)) := jetLabelSign (α i) • q i
  have hQ (i : Fin (n+1)) : ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0 := by
    have hn : ‖Q i‖ = ‖q i‖ := by
      dsimp only [Q, jetLabelSign]
      split <;> simp
    rw [hn]
    exact hq i
  let R (π : Equiv.Perm (Fin (n+1))) (y : RGAnchoredPositionTuple n) :=
    referencePlanar_sampledValue k (μ n (α ∘ π)) (y.val ∘ π) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (y.val i))
  have hR (π : Equiv.Perm (Fin (n+1))) :
      Summable (R π) ∧ (∑' y, R π y) =
        ∫ᵛ u, (∏ i, o4WardSamplingPhase (Q (π i)) (u i))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ n (α ∘ π)] := by
    let _ : IsFiniteMeasure (μ n (α ∘ π)).variation := hfin _
    exact s5_permutedSample_plateau D n Q hQ hzero π _ (hpin _)
  have hvalue (m : Fin (n+1) → JetMultiIndex) (y : RGAnchoredPositionTuple n) :=
    (o4PretrimEndpoint_value_eq_projected_of_neutral D ν n (fun i => (α i, m i)) y.val
      hdegree hcharge).trans (s5_projectedSample_zeroDerivative D ν n α m y.val)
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
      _ = _ := by
        rw [Summable.tsum_finsetSum (fun π _ => (hR π).1.mul_left (π.sign : ℂ))]
        simp only [tsum_mul_left, (hR _).2, o4ContinuumEndpointSymbol, Q, μ]
  · intro m _ hm
    simp only [hvalue, ite_eq_right hm, zero_mul, tsum_zero]
  · simp

/-- The quartic at zero is the signed continuum quartic on the same
measure family, in the project pair order (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem o4PretrimEndpoint_quartic_of_finitePinned (s : ℝ)
    (hfin : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks ν 3 b).variation)
    (hpin : ∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks ν 3 b).variation, u 0 = 0) :
    ((o4PretrimEndpoint D ν).localReadout s).quartic = o4ContinuumEndpointSymbol ν 3 id 0 := by
  have hs := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D 0).1
  exact o4PretrimEndpoint_symbol_eq_of_finitePinned D ν 3 id
    ⟨by decide, by decide, jetQuarticWord_balanced⟩
    (jetQuarticWord_momentum D.shell.p) 0 (fun _ => by simpa using hs.le)
    (by simp [jetQuasiMomentum]) hfin hpin

/-- For a same-flavour quadratic the two signed momenta cancel. The
quasi-momentum symbol therefore agrees on the whole shell-zero plateau. -/
theorem o4PretrimEndpoint_quadratic_of_finitePinned (w : Fin 2) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ jetEnlargedSamplingRadius D 0)
    (hfin : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks ν 1 b).variation)
    (hpin : ∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks ν 1 b).variation, u 0 = 0) :
    (o4PretrimEndpoint D ν).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      o4ContinuumEndpointSymbol ν 1 (jetQuadraticLabels w) (fun _ => q) := by
  have hlabels : (fun i => (jetQuadraticWord w JetMultiIndex.zero i).1) = jetQuadraticLabels w := by
    funext i
    fin_cases i <;> rfl
  have hword : (fun i => (jetQuadraticLabels w i, JetMultiIndex.zero)) =
      jetQuadraticWord w JetMultiIndex.zero := by
    funext i
    fin_cases i <;> rfl
  exact o4PretrimEndpoint_symbol_eq_of_finitePinned D ν 1 (jetQuadraticLabels w)
    ⟨by decide, by decide, hlabels ▸ jetQuadraticWord_balanced w JetMultiIndex.zero⟩
    (hword.symm ▸ jetQuadraticWord_momentum D.shell.p w JetMultiIndex.zero)
    (fun _ => q) (fun _ => hq)
    (by fin_cases w <;> simp [jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
      jetLabelSign, jetBlackLabel, jetWhiteLabel])
    hfin hpin

/-- The derivative of the signed continuum quadratic germ is the actual
S5 slope readout with the same white-leg sign (§5.4.1 [`sec:infrared-scales`]). -/
theorem o4PretrimEndpoint_slope_of_finitePinned (s : ℝ) (w a : Fin 2)
    (hfin : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks ν 1 b).variation)
    (hpin : ∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks ν 1 b).variation, u 0 = 0) :
    ((o4PretrimEndpoint D ν).localReadout s).slope w a =
      deriv (fun t : ℝ => o4ContinuumEndpointSymbol ν 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) 0 := by
  have hnorm : ‖jetMomentumBasis a‖ = 1 := by
    unfold jetMomentumBasis
    split <;> simp [Prod.norm_def]
  have hg : (fun t : ℝ => (o4PretrimEndpoint D ν).symbol 1 (jetQuadraticLabels w)
      (fun _ => t • jetMomentumBasis a)) =ᶠ[𝓝 0]
      (fun t : ℝ => o4ContinuumEndpointSymbol ν 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨_, (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D 0).1, ?_⟩
    intro t ht
    apply o4PretrimEndpoint_quadratic_of_finitePinned D ν w _ _ hfin hpin
    simpa only [norm_smul, hnorm, mul_one, Real.norm_eq_abs, Real.dist_eq, sub_zero] using ht.le
  exact hg.deriv_eq

end TiltedIsing.Impl.RG
