-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFinite
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDegree
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.RG.ReferenceUVTorusShellIdentity
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVacuumBlocks
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import Mathlib.Tactic

/-! # The Fourier-tested shell sum for the transported C.3 band -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topFullCoefficient_map_fermionPerm
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (χ : Fin q → Bool)
    (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) (p : Equiv.Perm (Fin f)) :
    let W := fun (β' : Fin f → Bool × Bool) k => nativeUVC3TopFullCoefficient (r := r)
      L hL v top h M χ β' k
    (W β j).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin q))) =
      (p.sign : ℂ) • W (β ∘ p) j := by
  intro W
  let A := nativeUVC3TopFullOrderedCoefficient (r := r) (q := q) (f := f) L hL v top h M
  let t := Equiv.refl (Fin q)
  have he := referenceUV_symmetrizeCoefficient_map_permute A χ β j p t
  change W (β ∘ p) ((p.sumCongr t).symm j) =
    (p.sign : ℂ) • (W β j).map (fun y => y ∘ p.sumCongr t) at he
  rw [show W (β ∘ p) ((p.sumCongr t).symm j) = W (β ∘ p) j from
    nativeUVC3TopFullCoefficient_anchor_eq L hL v top h M χ (β ∘ p) _ _] at he
  have hs : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hsign | hsign <;> simp [hsign]
  symm
  simpa only [smul_smul, hs, one_smul] using
    congrArg (fun ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ => (p.sign : ℂ) • ν) he

/-- A labeled Fourier pairing of the lower-band coefficient reads the
finite sum of spatial contractions of the upper-band coefficients.
The bare order fixes the block index even if the probes require a
larger Fourier carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_fourier_eq_shellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (hh : h ≤ (M+1 : ℕ)) (hk : k ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) (p : Fin u.card → ReferenceDensityRetainedMode L hL ambient)
    (l : Fin q → ℤ × ℤ) :
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, referenceUV_sourceFourierTest L (l a) (y (.inr a))) *
      ∏ a, Complex.exp (referenceDensityTorusRawFourierPhase L (p a).val
        (if (α a).2 then y (.inl a) else -y (.inl a)))
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j]) =
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopConnectedShellContraction (r := r) L hL top M ambient h k v χ u α] := by
  classical
  intro g
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let P := referenceUV_fourierTestMap L hL ambient α p E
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
  let Q (a : Bool × Bool) x := P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
  have hQc (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hbQ (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let P' := P.toContinuousLinearMap
    exact ⟨‖P'‖ * K, fun x => (P'.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htest (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQc hbQ φ
      (fun a => (hφ a).measurable) hbφ
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
  let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
  let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
  let heven : ∀ i, GrassmannEven (X i) := fun i => (HX i).2
  let W := referenceUV_formalSourceLog
    (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top k M ambient) LinearMap.id)
      (fun i => ⟨X i, heven i⟩))
  let D := 2*(r+q)
  let I := ReferenceUVIncomingBlock (Fin (r+q)) D
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let J := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
  let K := (Finset.univ : Finset I).powerset.filter (fun S =>
    J = referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
  let A := fun i : I => referenceUV_evenExteriorDegree
    (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
  let C := -nativeUVC3BandCovariance L hL h k ambient
  let read := (monomialBasis d).coord u
  let c := (r.factorial : ℂ) * (q.factorial : ℂ)
  let denominator := c * (u.card.factorial : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r) (by exact_mod_cast Nat.factorial_ne_zero q)
  have hd : denominator ≠ 0 := mul_ne_zero hc (by exact_mod_cast Nat.factorial_ne_zero u.card)
  have hdeg := nativeUVC3TopFormalLog_incomingDegree_le_bareOrder (r := r)
    L hL top k M ambient hk hambient v hv χ φ hφ hbφ
  have hformal := nativeUVC3TopFormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    L hL top h k M ambient P (fun i => ⟨X i, heven i⟩) D (fun S hS f hf =>
      hdeg S hS f (by dsimp only [D] at hf; omega))
  have hStep := nativeUVC3TopFormalLog_coord_eq_restoredPairings (r := r)
    L hL top h M ambient hh hambient v hv χ φ hφ u j P (fun β => (htest β).1) (fun β => (htest β).2)
  have hFourier := referenceUV_alternatingFamily_pair_fourier L hL ambient φ
    (fun a => (hφ a).measurable) hbφ u
    (fun β => nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)
    (fun β => topFullCoefficient_finiteVariation L hL v hv top h M χ β j)
    (fun β p => topFullCoefficient_map_fermionPerm L hL v top h M χ β j p) α p
  have hh := hStep.trans hFourier
  dsimp only at hh hformal
  rw [hformal, map_sum] at hh
  change c⁻¹ * (∑ S ∈ K, read (gaussianCovarianceJointCumulant C
      (fun i : S => referenceUV_externalSubstitution P (A i.val).val))) =
    (u.card.factorial : ℂ) * (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j]) at hh
  let B (S : K) := referenceUV_incomingBlockEnumeration S.val (Finset.mem_filter.mp S.property).2
  let ν (S : K) := nativeUVC3TopShellBlockContraction L hL top M ambient h k v S.val (B S) χ u α
  have hν (S : K) : (ν S).Integrable g := by
    have := nativeUVC3TopShellBlockContraction_finiteVariation L hL top M ambient h k v hv S.val (B S) χ u α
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
    · have hb := nativeUVC3TopShellBlockContraction_pair_fourier_of_occupied
        L hL top M ambient h k hk hambient v hv S.val (B S) ho χ u α p φ hφ hbφ basis
      change denominator * (∫ᵛ y, ((∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν S]) =
        read (gaussianCovarianceJointCumulant C
          (fun i : S.val => referenceUV_externalSubstitution P (A i.val).val)) at hb
      rw [htestOrder] at hb
      exact hb
    · have hz : ν S = 0 := by
        unfold ν nativeUVC3TopShellBlockContraction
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

end TiltedIsing.Impl.Reference
