-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusTheoremOne
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedCumulantReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Field coordinates of the scale-zero logarithm

For (O2b), project the Fourier probes onto the fixed infrared carrier before
estimating the exterior test. The positive exterior degrees are weighted in
the source-free part of item 1 of the reference bounds.
-/

public section

open MeasureTheory PowerSeries
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem irSelector_some_injective (L : ℝ) (hL : 0 < L) (N : ℕ)
    {i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))}
    {a : Fin (referenceIRDim L hL)}
    (hi : referenceIRSelector L hL N i = some a)
    (hj : referenceIRSelector L hL N j = some a) : i = j := by
  unfold referenceIRSelector at hi hj
  split at hi <;> split at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hi hj
  have he := (Fintype.equivFin (ReferenceIRMode L hL)).injective (hi.trans hj.symm)
  obtain ⟨hc, hk⟩ := ReferenceIRMode.mk_inj he
  exact (referenceDensityTorusFieldModeEquiv L hL N).symm.injective (Prod.ext hc (Subtype.ext hk))

/-- A field probe projected to the infrared carrier has a norm bound independent
of the ambient cutoff. -/
theorem referenceIRProjectedPositionFieldVector_norm_le
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω black : Bool) (x : ℝ × ℝ) :
    ‖partialGeneratorMap (referenceIRSelector L hL N)
        (referenceUV_positionFieldVector L hL N ω black x)‖ ≤
      ‖((L : ℂ)^2)⁻¹‖ * (referenceIRDim L hL : ℝ) := by
  classical
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let f := referenceIRSelector L hL N
  let s := (Finset.univ : Finset (Fin n)).filter (fun i => (f i).isSome)
  -- Use the number of labels in the image of the partial selector.
  have hc : s.card ≤ referenceIRDim L hL := by
    let e (i : s) : Fin (referenceIRDim L hL) :=
      (f i.val).get (Finset.mem_filter.mp i.property).2
    have he (i : s) : f i.val = some (e i) := (Option.some_get _).symm
    have hinj : Function.Injective e := by
      intro i j h
      exact Subtype.ext (irSelector_some_injective L hL N (he i) (h ▸ he j))
    simpa using Fintype.card_le_of_injective e hinj
  let b (k : Fin (referenceIRDim L hL)) := if black then blackVector k else whiteVector k
  let c (i : Fin n) := referenceUV_positionProbe L hL N ω (if black then x else -x) i
  have hn (k : Fin (referenceIRDim L hL)) : ‖b k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    cases black <;> simp only [b, Bool.false_eq_true, ite_false, ite_true, blackVector, whiteVector] <;>
      rw [Pi.single_apply] <;> split_ifs <;> simp
  have hprobe (i : Fin n) : ‖c i‖ ≤ ‖((L : ℂ)^2)⁻¹‖ := by
    unfold c referenceUV_positionProbe
    dsimp only
    split
    · simp [norm_mul, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
    · rw [norm_zero]
      exact norm_nonneg _
  unfold referenceUV_positionFieldVector
  rw [map_sum, ← Finset.sum_filter_of_ne (p := fun i => (f i).isSome) (by
    intro i _ hi
    cases hf : f i with
    | none =>
      exfalso
      apply hi
      change partialGeneratorMap f (c i • (if black then blackVector i else whiteVector i)) = 0
      cases black <;> simp [hf]
    | some k => simp [hf])]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, ‖((L : ℂ)^2)⁻¹‖ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have ht := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht
      have hterm : partialGeneratorMap f (if black then blackVector i else whiteVector i) = b k := by
        cases black <;> simp [b, hk]
      rw [map_smul, hterm, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hn k) (norm_nonneg _)).trans (by simpa using hprobe i)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (norm_nonneg _)

/-- Restoring the common translation costs the square-torus area. -/
theorem restoredPair_norm_le {f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x, ‖T x‖ ≤ C) :
    ‖∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]‖ ≤
      (C * L^2) * μ.variation.real Set.univ := by
  let ν := referenceUV_restoreCoefficient L μ
  let ξ := ((volume : Measure (ReferenceUVSquareTorus L)).prod μ.variation).map
    (referenceUV_restoreLift L)
  have hν : ν.variation ≤ ξ := referenceUV_restoreCoefficient_variation_le L μ
  haveI : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le ξ hν
  have hξ : ξ Set.univ = ENNReal.ofReal (L^2) * μ.variation Set.univ := by
    unfold ξ
    rw [Measure.map_apply (referenceUV_restoreLift_measurable L) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, referenceUV_squareTorus_haarArea L hL]
  have hv : ν.variation.real Set.univ ≤ L^2 * μ.variation.real Set.univ := by
    have h := (Measure.le_iff'.mp hν) Set.univ
    rw [hξ] at h
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L)] using
      ENNReal.toReal_mono (by finiteness) h
  calc
    _ ≤ C * ‖ContinuousLinearMap.mul ℝ ℂ‖ * ν.variation.real Set.univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hT)
    _ ≤ C * (L^2 * μ.variation.real Set.univ) := by
      exact mul_le_mul (by simpa using
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) hC) hv
        ENNReal.toReal_nonneg hC
    _ = _ := by ring

/-- The projected logarithm at positive coupling order is the exterior pairing
with the actual restored field coefficients. -/
theorem gmt20WardScaleZeroLog_coord_eq_restoredPairings
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (N r : ℕ) (hr : 0 < r)
    (u : Finset (Fin (2 * referenceIRDim L hL))) (j : Fin u.card ⊕ Fin 0) :
    let v := referenceUV_gaussianTorusPotential L
    let Q := fun (α : Bool × Bool) x => partialGeneratorMap (referenceIRSelector L hL N)
      (referenceUV_positionFieldVector L hL N α.1 α.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    (monomialBasis (referenceIRDim L hL)).coord u
      ((referenceIRProjection L hL N
        (PowerSeries.coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N))) :
          Algebra.even (referenceIRDim L hL)) : Algebra (referenceIRDim L hL)) =
      ∑ β, ∫ᵛ y, T β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r) L hL v Fin.elim0 β N 0 N j] := by
  intro v Q T
  haveI : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨vInf,v₁,v₂,_,_,_,hv⟩ := referenceUV_gaussianTorusPotential_bounds 0 le_rfl
  have hv := hv L hL₁
  let ψ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let J := partialGeneratorMap (referenceIRSelector L hL N)
  let X (i : Fin (r+0)) :=
    ∫ z, referenceUV_bareSpatialVertex L hL N v Fin.elim0 ψ i z
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 0 i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))
  let V := referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)
  have hX (i : Fin (r+0)) : X i = V := by
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := 0)).surjective i
    cases a with
    | inl a =>
      unfold X V
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL N v hv.continuous hv.even,
        referenceUV_potentialFourier_gaussianTorusPotential P hP]
    | inr a => exact Fin.elim0 a
  have ht (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q
      (fun a => J.continuous_of_finiteDimensional.comp
        (referenceUV_positionFieldVector_continuous L hL N a.1 a.2))
      (fun a => ⟨_, referenceIRProjectedPositionFieldVector_norm_le L hL N a.1 a.2⟩)
      ψ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have he := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant (r := r) (q := 0)
    L hL N 0 N v hv.continuous Fin.elim0 ψ (fun i => Fin.elim0 i) u j J
    (fun β => (ht β).1) (fun β => (ht β).2)
  change _ = (((r.factorial : ℂ) * ((0 : ℕ).factorial : ℂ))⁻¹) *
    (monomialBasis _).coord u (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL 0 (0+(N : ℤ)) N)
      (fun i => referenceUV_externalSubstitution J (X i))) at he
  simp only [hX, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at he
  have hf := gmt20WardScaleZeroLog_irProjection_eq_fullLabel P L hL N r
  rw [referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant] at hf
  have hc := congrArg ((monomialBasis (referenceIRDim L hL)).coord u) hf
  simp only [map_smul, smul_eq_mul] at hc
  rw [he]
  refine Eq.symm ?_
  calc
    _ = (r.factorial : ℂ)⁻¹ * _ := congrArg (fun c : ℂ => (r.factorial : ℂ)⁻¹ * c) hc.symm
    _ = _ := by
      rw [← mul_assoc, inv_mul_cancel₀, one_mul]
      exact_mod_cast Nat.factorial_ne_zero r

/-- The field-only exterior test is uniformly bounded by the projected probe norms. -/
theorem exteriorTest_uniform_bound {d : ℕ} (u : Finset (Fin (2*d)))
    (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d,
        (∀ a x, ‖Q a x‖ ≤ D) → ∀ (β : Fin u.card → Bool × Bool) y,
          ‖referenceUV_exteriorCoefficientTest u β Q
            (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) y‖ ≤ C := by
  let A := ((monomialBasis d).coord u).compMultilinearMap
    (ExteriorAlgebra.ιMulti ℂ u.card).toMultilinearMap
  let b := Pi.basisFun ℂ (Fin (2*d))
  let C := ∑ a : Fin u.card → Fin (2*d), D^u.card * ‖A (fun i => b (a i))‖
  refine ⟨max C 0, le_max_right _ _, fun Q hQ β y => ?_⟩
  let z (i : Fin u.card) := Q (β i) (y (.inl i))
  have he : A z = ∑ a : Fin u.card → Fin (2*d),
      (∏ i, b.coord (a i) (z i)) * A (fun i => b (a i)) := by
    conv_lhs => rw [← funext (fun i => b.sum_repr (z i))]
    simp only [A.map_sum, A.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  unfold referenceUV_exteriorCoefficientTest
  rw [Fintype.prod_empty, one_mul]
  change ‖A z‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_) (le_max_left _ _))
  rw [norm_mul, norm_prod, ← show (∏ _ : Fin u.card, D) = D^u.card by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (norm_nonneg _)
  simpa only [b, Module.Basis.coord_apply, Pi.basisFun_repr] using
    (norm_le_pi_norm (z i) (a i)).trans (hQ _ _)

/-- The positive even exterior coordinates of the projected logarithm have a
geometric majorant on a coupling radius chosen before the volume. -/
theorem gmt20WardScaleZeroLog_fieldCoordBound (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) :
    ∃ R > (0 : ℝ), ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N r : ℕ) (u : Finset (Fin (2 * referenceIRDim L hL))),
        0 < r → 2 ≤ u.card → Even u.card →
        ‖(monomialBasis (referenceIRDim L hL)).coord u
          ((referenceIRProjection L hL N
            (PowerSeries.coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N))) :
              Algebra.even (referenceIRDim L hL)) : Algebra (referenceIRDim L hL))‖ *
          R^r ≤ K := by
  classical
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,ρ,hρ,hUV⟩ := referenceUV_theoremOne_item1 ε hε hsmall
  obtain ⟨vInf,v₁,v₂,hInf,h₁,h₂,hv⟩ := referenceUV_gaussianTorusPotential_bounds κ hκ.le
  obtain ⟨R,hR,A,hA,hBound⟩ := hUV vInf v₁ v₂ hInf h₁ h₂
  refine ⟨R,hR,fun L hL hL₁ => ?_⟩
  letI : Fact (0 < L) := ⟨hL⟩
  let d := referenceIRDim L hL
  let v := referenceUV_gaussianTorusPotential L
  let D := ‖((L : ℂ)^2)⁻¹‖ * (d : ℝ)
  let a := referenceUV_fermionFugacity ε 0
  have ha : 0 < a := by unfold a referenceUV_fermionFugacity; positivity
  let g := ENNReal.ofReal R
  choose C hC htest using (fun u : Finset (Fin (2*d)) => exteriorTest_uniform_bound u D)
  let K (u : Finset (Fin (2*d))) := (C u * L^2) * ((A * g).toReal / a^u.card)
  have hK (u) : 0 ≤ K u :=
    mul_nonneg (mul_nonneg (hC u) (sq_nonneg L))
      (div_nonneg ENNReal.toReal_nonneg (pow_nonneg ha.le _))
  refine ⟨∑ u, K u, Finset.sum_nonneg (fun u _ => hK u), fun N r u hr hu hue => ?_⟩
  let j : Fin u.card ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
  let mass := referenceUV_torusSteinerInputMass L hL v N 0 N κ a
  have H : referenceUV_uvJointMass g 0 mass ≤ A*g := by
    have H := (hBound L hL hL₁ v (hv L hL₁) N 0 N le_rfl (by simp) R hR.le le_rfl).2.2
    simpa [referenceUV_uvNormScale, g, mass, a] using H
  have hsingle : g^r * mass r 0 u.card ≤ A*g := by
    apply le_trans _ H
    unfold referenceUV_uvJointMass
    calc
      _ = g^r * (0 : ℝ≥0∞)^0 * mass r 0 u.card := by rw [pow_zero, mul_one]
      _ ≤ ∑' f, g^r * (0 : ℝ≥0∞)^0 * mass r 0 f := ENNReal.le_tsum (f := fun f => g^r * (0 : ℝ≥0∞)^0 * mass r 0 f) u.card
      _ ≤ ∑' q, ∑' f, g^r * (0 : ℝ≥0∞)^q * mass r q f := ENNReal.le_tsum (f := fun q => ∑' f, g^r * (0 : ℝ≥0∞)^q * mass r q f) 0
      _ ≤ _ := ENNReal.le_tsum (f := fun k => ∑' q, ∑' f, g^k * (0 : ℝ≥0∞)^q * mass k q f) r
  let μ (β : Fin u.card → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) β N 0 N j
  have hi (β : Fin u.card → Bool × Bool) : IsFiniteMeasure (μ β).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v Fin.elim0 β N 0 N j
  haveI : Nonempty (Fin u.card ⊕ Fin 0) := ⟨j⟩
  have hvar (β : Fin u.card → Bool × Bool) :
      (μ β).variation Set.univ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ β).variation := by
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le L κ hκ.le x
  have he : g^r * (ENNReal.ofReal (a^u.card) * ∑ β, (μ β).variation Set.univ) ≤ A*g := by
    apply le_trans _ hsingle
    unfold mass referenceUV_torusSteinerInputMass
    rw [dite_eq_left ⟨hu,hue⟩]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    calc
      _ ≤ ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ β).variation :=
        Finset.sum_le_sum fun β _ => hvar β
      _ = _ := by
        symm
        refine (Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
          (fun χ hχ => (hχ (Subsingleton.elim χ Fin.elim0)).elim)).trans ?_
        rfl
  have hb : R^r * (a^u.card * ∑ β, (μ β).variation.real Set.univ) ≤ (A*g).toReal := by
    have hf : A*g ≠ ⊤ := ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
    simpa [g, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _), ENNReal.toReal_sum, measureReal_def,
      measure_ne_top] using ENNReal.toReal_mono hf he
  have hb' : (∑ β, (μ β).variation.real Set.univ) * R^r ≤ (A*g).toReal / a^u.card := by
    apply (le_div_iff₀ (pow_pos ha _)).2
    convert hb using 1
    ring
  let Q (α : Bool × Bool) x := partialGeneratorMap (referenceIRSelector L hL N)
    (referenceUV_positionFieldVector L hL N α.1 α.2 x)
  let T (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
  rw [gmt20WardScaleZeroLog_coord_eq_restoredPairings P hP L hL hL₁ N r hr u j]
  change ‖∑ β, ∫ᵛ y, T β y ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_torusRestoredCoefficient (r := r) L hL v Fin.elim0 β N 0 N j]‖ * R^r ≤ _
  have hpair (β : Fin u.card → Bool × Bool) :
      ‖∫ᵛ y, T β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r) L hL v Fin.elim0 β N 0 N j]‖ ≤
        (C u * L^2) * (μ β).variation.real Set.univ := by
    have := hi β
    haveI : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v (hv L hL₁).continuous]
    exact restoredPair_norm_le L hL (μ β) (T β) (C u) (hC u)
      (htest u Q (fun a => referenceIRProjectedPositionFieldVector_norm_le L hL N a.1 a.2) β)
  refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun β _ => hpair β)) (pow_nonneg hR.le _)).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb' (mul_nonneg (hC u) (sq_nonneg L))).trans
    (Finset.single_le_sum (fun u _ => hK u) (Finset.mem_univ u))

end TiltedIsing.Impl.RG
