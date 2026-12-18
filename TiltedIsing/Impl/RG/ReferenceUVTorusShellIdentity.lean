-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionFinite
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockIdentity
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVacuumBlocks
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import Mathlib.Tactic

/-! # The shell identity of the restored torus coefficient measures -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A labeled Fourier pairing of the lower-band coefficient reads the
finite sum of spatial contractions of the upper-band coefficients.
The bare order fixes the block index even if the probes require a
larger Fourier carrier. -/
theorem referenceUV_torusRestoredCoefficient_pair_fourier_eq_shellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (l : Fin q → ℤ × ℤ) :
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, referenceUV_sourceFourierTest L (l a) (y (.inr a))) *
      ∏ a, Complex.exp (referenceDensityTorusRawFourierPhase L (p a).val
        (if (α a).2 then y (.inl a) else -y (.inl a)))
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h (s+n) j]) =
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α] := by
  classical
  intro g
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let k := h + (s : ℤ)
  let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let P := referenceUV_fourierTestMap L hL M α p E
  let φ := fun a => referenceUV_sourceFourierTest L (l a)
  have hφ (a : Fin q) : Continuous (φ a) := referenceUV_sourceFourierTest_continuous L _
  have hbφ (a y) : ‖φ a y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let ψ := fun a y => Complex.exp
    (referenceDensityTorusRawFourierPhase L (p a).val (if (α a).2 then y else -y))
  have hψ (a : Fin u.card) : Measurable (ψ a) := by
    have hc : Continuous (referenceDensityTorusRawFourierPhase L (p a).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    by_cases ha : (α a).2
    · simpa only [ψ, ite_eq_left ha, Function.comp_def] using
        (Complex.continuous_exp.comp hc).measurable
    · simpa only [ψ, ite_eq_right ha, Function.comp_def] using (Complex.continuous_exp.comp
        (hc.comp (continuous_neg : Continuous (fun y : ℝ × ℝ => -y)))).measurable
  have hbψ (a y) : ‖ψ a y‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  have hg : Measurable g :=
    (Finset.measurable_prod _ fun a _ => (hφ a).measurable.comp
      (measurable_pi_apply (Sum.inr a : Fin u.card ⊕ Fin q))).mul
      (Finset.measurable_prod _ fun a _ => (hψ a).comp
        (measurable_pi_apply (Sum.inl a : Fin u.card ⊕ Fin q)))
  have hbg (y) : ‖g y‖ ≤ 1 := by
    change ‖(∏ a, φ a (y (.inr a))) * ∏ a, ψ a (y (.inl a))‖ ≤ 1
    rw [norm_mul, norm_prod, norm_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hbφ a _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hbψ a _)
  let Q (a : Bool × Bool) x := P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
  have hQc (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hbQ (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let P' := P.toContinuousLinearMap
    exact ⟨‖P'‖ * K, fun x => (P'.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htest (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQc hbQ φ
      (fun a => (hφ a).measurable) hbφ
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
  let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
  let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
  let heven : ∀ i, GrassmannEven (X i) := fun i => (HX i).2
  let W := referenceUV_formalSourceLog
    (referenceUV_torusPartitionSeries L hL k (k+(n : ℤ)) M LinearMap.id X heven)
  let D := 2*(r+q)
  let I := ReferenceUVIncomingBlock (Fin (r+q)) D
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let J := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
  let K := (Finset.univ : Finset I).powerset.filter (fun S =>
    J = referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
  let A := fun i : I => referenceUV_evenExteriorDegree
    (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
  let C := -referenceUV_bandCovariance L hL h k M
  let read := (monomialBasis d).coord u
  let c := (r.factorial : ℂ) * (q.factorial : ℂ)
  let denominator := c * (u.card.factorial : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r) (by exact_mod_cast Nat.factorial_ne_zero q)
  have hd : denominator ≠ 0 := mul_ne_zero hc (by exact_mod_cast Nat.factorial_ne_zero u.card)
  have hdeg := referenceUV_torusFormalLog_incomingDegree_le_bareOrder (r := r)
    L hL M k n v hv χ φ hφ hbφ
  have hformal := referenceUV_torusFormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    L hL h k (k+(n : ℤ)) M P X heven D (fun S hS f hf =>
      hdeg S hS f (by dsimp only [D] at hf; omega))
  have hStep := referenceUV_torusShellStep_by_exteriorDegree_eq_restoredPairings (r := r)
    L hL M h k (s+n) v hv χ φ hφ u j P (fun β => (htest β).1) (fun β => (htest β).2)
  have hFourier := referenceUV_torusRestoredCoefficient_pair_fourier (r := r)
    L hL M h (s+n) v hv χ φ (fun a => (hφ a).measurable) hbφ u j α p
  have hcomp := referenceUV_torusFormalLog_fullLabel_shellStep_by_exteriorDegree
    L hL h k (h+((s+n : ℕ) : ℤ)) M P X heven
  have hk : h+((s+n : ℕ) : ℤ) = k+(n : ℤ) := by dsimp only [k]; omega
  have hh := hStep.trans hFourier
  dsimp only at hh hcomp hformal
  rw [hcomp, hk] at hh
  rw [hformal, map_sum] at hh
  change c⁻¹ * (∑ S ∈ K, read (gaussianCovarianceJointCumulant C
      (fun i : S => referenceUV_externalSubstitution P (A i.val).val))) =
    (u.card.factorial : ℂ) * (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h (s+n) j]) at hh
  let B (S : K) := referenceUV_incomingBlockEnumeration S.val (Finset.mem_filter.mp S.property).2
  let ν (S : K) := referenceUV_torusShellBlockContraction L hL M h s n v S.val (B S) χ u α
  have hν (S : K) : (ν S).Integrable g := by
    have := referenceUV_torusShellBlockContraction_finiteVariation L hL M h s n v hv S.val (B S) χ u α
    exact Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbg)
  let basis := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  have htestOrder : (fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))) = g :=
    funext fun _ => mul_comm _ _
  have hB (S : K) : denominator * (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ν S]) =
      read (gaussianCovarianceJointCumulant C
        (fun i : S.val => referenceUV_externalSubstitution P (A i.val).val)) := by
    by_cases ho : ∀ i : S.val, 0 < i.val.2.val + (B S).sourceOrder i ∧ Even i.val.2.val
    · have hb := referenceUV_torusShellBlockContraction_pair_fourier_of_occupied
        L hL M h s n v hv S.val (B S) ho χ u α p φ hφ hbφ basis
      change denominator * (∫ᵛ y, ((∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν S]) =
        read (gaussianCovarianceJointCumulant C
          (fun i : S.val => referenceUV_externalSubstitution P (A i.val).val)) at hb
      rw [htestOrder] at hb
      exact hb
    · have hz : ν S = 0 := by
        unfold ν referenceUV_torusShellBlockContraction
        dsimp only
        apply dite_eq_right
        intro h'
        apply ho
        intro i
        let e := Fintype.equivFin S.val
        have hi := h' (e i)
        change 0 < (e.symm (e i)).val.2.val + (B S).sourceOrder (e.symm (e i)) ∧
          Even (e.symm (e i)).val.2.val at hi
        rw [e.symm_apply_apply] at hi
        exact hi
      have hout : 0 < u.card + q := by
        rcases j with j | j <;> have := j.isLt <;> omega
      have hb := referenceUV_torusIncomingBlockCumulant_coord_eq_zero_of_inactive S.val
        (B S) u hout C P (fun i => coeff (referenceUV_incomingBlockIndex i.val) W) ho
      rw [hz, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
      exact hb.symm
  apply mul_left_cancel₀ hd
  calc
    _ = ∑ S ∈ K, read (gaussianCovarianceJointCumulant C
        (fun i : S => referenceUV_externalSubstitution P (A i.val).val)) := by
      rw [show denominator = c * (u.card.factorial : ℂ) from rfl, mul_assoc, ← hh,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = _ := by
      rw [← Finset.sum_attach K]
      change _ = denominator * (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ S ∈ K.attach, ν S])
      rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun S _ => hν S), Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => (hB S).symm

/-- The restored lower-band coefficient equals the connected contraction
of the restored intermediate coefficients. This is an equality of
complex measures on the cell, including their collision mass. -/
theorem referenceUV_torusRestoredCoefficient_eq_shellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) :
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h (s+n) j =
      referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α := by
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h (s+n) j
  let ν := referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α
  have hW := referenceUV_torusRestoredCoefficient_ae_central (r := r)
    L hL v χ α M h (s+n) j
  have : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α M h (s+n) j
  obtain ⟨hfinite, hν⟩ := referenceUV_torusConnectedShellContraction_finite_central (r := r)
    L hL M h s n v hv χ u α
  have : IsFiniteMeasure ν.variation := hfinite
  change W = ν
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL M α hW hν
  intro M' hMM' p l g
  have hM' : h + (s : ℤ) + (n : ℤ) ≤ M' := hM.trans (by exact_mod_cast hMM')
  have hw := referenceUV_torusRestoredCoefficient_eq_of_ambient (r := r)
    L hL v χ α M M' h (s+n) (by push_cast; omega) (by push_cast; omega) j
  have hc := referenceUV_torusConnectedShellContraction_eq_of_ambient (r := r)
    L hL M M' h s n hM hM' v χ u α
  rw [hw, hc]
  exact referenceUV_torusRestoredCoefficient_pair_fourier_eq_shellContraction (r := r)
    L hL M' h s n v hv χ u j α p l

end TiltedIsing.Impl.RG
