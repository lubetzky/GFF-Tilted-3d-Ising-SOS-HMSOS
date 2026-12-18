-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulationPartition
public import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedBudgets
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardDecay
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedCumulantReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourceMarginal
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # The scalar one-source cancellation for the modulated potential -/

public section

open MeasureTheory
namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem toSquareTorus_sub (L : ℝ) (x y : ℝ × ℝ) :
    referenceUV_toSquareTorus L (x-y) = referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
  Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)

private theorem positionDensity_eq_densityOnTorus (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_positionDensity L hL M ω x =
      referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) := by
  rw [referenceUV_densityOnTorus_lift_eq_positionProbes]
  simp [referenceUV_positionDensity, referenceUV_colourLinear, Module.Basis.constr_apply_fintype, psiB, psiW, blackVector, whiteVector]

private theorem density_eq_at_lift (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    referenceUV_positionDensity L hL M ω (referenceUV_squareCellLift L z) =
      referenceUV_densityOnTorus L hL M ω z := by
  rw [positionDensity_eq_densityOnTorus, referenceUV_squareCellLift_quotient]

set_option backward.isDefEq.respectTransparency false in
/-- Integrating a coupling vertex on the spatial bare chart inserts
the Fourier interaction with the potential reflected to account for
the order of the two density positions. -/
theorem referenceUV_bareSpatialVertex_integral_coupling_reflected
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (i : Fin r) :
    let j : Fin (r+q) := finSumFinEquiv (Sum.inl i)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ j x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r q j => m)) =
      referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L (v ∘ Neg.neg)) := by
  intro j m
  let X := ℝ × ℝ
  let T := ReferenceUVSquareTorus L
  let lift := referenceUV_squareCellLift L
  let F (x : X × X) := v (referenceUV_toSquareTorus L (x.1-x.2)) •
    (referenceUV_positionDensity L hL M false x.1 * referenceUV_positionDensity L hL M true x.2)
  let G (z : T × T) := v (z.1-z.2) •
    (referenceUV_densityOnTorus L hL M false z.1 * referenceUV_densityOnTorus L hL M true z.2)
  have hρ (ω : Bool) : StronglyMeasurable (referenceUV_positionDensity L hL M ω) := by
    rw [show referenceUV_positionDensity L hL M ω =
      fun x => referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) from
        funext (positionDensity_eq_densityOnTorus L hL M ω)]
    exact (referenceUV_densityOnTorus_continuous L hL M ω).stronglyMeasurable.comp_measurable
      (referenceUV_toSquareTorus_measurable L)
  have hF : StronglyMeasurable F :=
    (hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
      (measurable_fst.sub measurable_snd))).stronglyMeasurable.smul
      (((hρ false).comp_measurable measurable_fst).mul ((hρ true).comp_measurable measurable_snd))
  have hcell := (referenceUV_squareCellLift_preserving L).prod (referenceUV_squareCellLift_preserving L)
  calc
    _ = ∫ z, F z ∂m.prod m := by
      unfold j ReferenceUVBareFinVertexSites referenceUV_bareSpatialVertex
      rw [show (finSumFinEquiv (m := r) (n := q)).symm
        (finSumFinEquiv (Sum.inl i)) = Sum.inl i from finSumFinEquiv.symm_apply_apply _]
      change (∫ x : Fin 2 → X, F (x 0,x 1) ∂(Measure.pi fun _ => m)) = _
      haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
      exact (measurePreserving_finTwoArrow m).integral_comp' F
    _ = ∫ z : T × T, F (lift z.1,lift z.2) := by
      have hmap : (volume : Measure (T × T)).map (fun z => (lift z.1,lift z.2)) = m.prod m :=
        hcell.map_eq
      rw [← hmap]
      exact integral_map hcell.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ z : T × T, G z := by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold F G lift
      rw [toSquareTorus_sub L, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient,
        density_eq_at_lift, density_eq_at_lift]
    _ = _ := referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_reflected L M v hv


private theorem list_prod_eq_pow_of_absent {I A : Type*} [Monoid A]
    (a : I) (l : List I) (X : I → A) (V : A) (hX : ∀ i ≠ a, X i = V)
    (ha : a ∉ l) : (l.map X).prod = V^l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [List.map_cons, List.prod_cons, hX i (Ne.symm ha.1), ih ha.2,
      List.length_cons, pow_succ']

private theorem list_prod_eq_mark_mul_pow {I A : Type*} [Monoid A]
    (a : I) (l : List I) (X : I → A) (V : A) (hX : ∀ i ≠ a, X i = V)
    (hcomm : Commute V (X a)) (ha : a ∈ l) (hn : l.Nodup) :
    ∃ m : ℕ, (l.map X).prod = X a * V^m := by
  induction l with
  | nil => simp at ha
  | cons i l ih =>
    rw [List.mem_cons] at ha
    have hn' := List.nodup_cons.mp hn
    rcases ha with rfl | ha
    · exact ⟨l.length, by
        rw [List.map_cons, List.prod_cons, list_prod_eq_pow_of_absent a l X V hX hn'.1]⟩
    · obtain ⟨m,hm⟩ := ih ha hn'.2
      refine ⟨m+1, ?_⟩
      rw [List.map_cons, List.prod_cons, hX i (fun h => hn'.1 (h.symm ▸ ha)), hm,
        ← mul_assoc, hcomm.eq, mul_assoc, pow_succ']

/-- The connected cumulant vanishes if every moment containing its unique mark vanishes. -/
theorem oneMarkedCumulant_eq_zero_of_moments {I : Type*} [Fintype I] [LinearOrder I]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (a : I) (X : I → Algebra n) (V : Algebra n) (hX : ∀ i ≠ a, X i = V)
    (hcomm : Commute V (X a))
    (hz : ∀ r : ℕ, gaussianCovarianceFunctional C (X a * V^r) = 0) :
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X i)) = 0 := by
  classical
  let J := referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
  let E := externalCovarianceFunctional (d := d) C
  let Y := fun i => J (X i)
  change gaussianCovarianceJointCumulant C Y = 0
  rw [← firstSourceCumulantMultilinear_gaussian]
  unfold firstSourceCumulantMultilinear
  simp only [sum_apply, smul_apply]
  apply Finset.sum_eq_zero
  intro k _
  suffices (∑ f : I → Fin k, (if Function.Surjective f then
      firstSourceBlockMomentMultilinear E f else 0) Y) = 0 by rw [this, smul_zero]
  apply Finset.sum_eq_zero
  intro f _
  split_ifs
  · rw [firstSourceBlockMomentMultilinear_apply]
    apply List.prod_eq_zero
    apply List.mem_ofFn.mpr
    refine ⟨f a, ?_⟩
    let l := (firstSourceLabelFibers f (f a)).sort (· ≤ ·)
    have ha : a ∈ l := by simp [l, firstSourceLabelFibers]
    obtain ⟨r,hr⟩ := list_prod_eq_mark_mul_pow a l X V hX hcomm ha (Finset.sort_nodup _ _)
    change E (l.map Y).prod = 0
    rw [show l.map Y = (l.map X).map J from (List.map_map ..).symm, ← map_list_prod, hr]
    have he (Z : Algebra n) : E (J Z) = gaussianCovarianceFunctional C Z • (1 : Algebra d) := by
      unfold E J referenceUV_externalSubstitution
      rw [LinearMap.comp_zero, add_zero, ← mul_one (ExteriorAlgebra.map _ Z),
        ← (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))).map_one]
      exact externalCovarianceFunctional_separated C Z (1 : Algebra d)
    rw [he, hz, zero_smul]
  · simp

/-- The pinned scalar one-source coefficient vanishes on every band when
the reflected Fourier readout is a modulation of the Ward sample. -/
theorem referenceUV_torusCoefficient_oneSourceScalar_eq_zero_of_modulatedSample
    (P : GMT20WardTorusParameters) (σ : ℝ × ℝ) (r : ℕ) (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hHat : referenceUV_potentialFourier L (v ∘ Neg.neg) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample P L))
    (χ : Fin 1 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 1) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  classical
  let Z := (Fin 0 ⊕ Fin 1) → ℝ × ℝ
  let μ := referenceUV_torusCoefficient (r := r) L hL v χ α M h n j
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j
  let u : Finset (Fin (2*0)) := ∅
  let J : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
    GeneratorSpace 0 := 0
  let φ : Fin 1 → ℝ × ℝ → ℂ := fun _ _ => 1
  let a : Fin (r+1) := (finSumFinEquiv (m := r) (n := 1)) (.inr 0)
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let X (i : Fin (r+1)) :=
    ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 1 i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))
  let vHat := referenceDensityModulatedSample σ (gmt20WardPotentialSample P L)
  let V := referenceDensityTorusInteraction L hL M 1 vHat
  have hX (i : Fin (r+1)) (hi : i ≠ a) : X i = V := by
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := 1)).surjective i
    cases b with
    | inl b =>
      unfold X V
      rw [referenceUV_bareSpatialVertex_integral_coupling_reflected L hL M v hv, hHat]
    | inr b => exact (hi (by rw [Subsingleton.elim b 0])).elim
  have hS : X a = ∫ z : ReferenceUVSquareTorus L, (1 : ℂ) • referenceUV_densityOnTorus L hL M (χ 0) z := by
    exact referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ φ (fun _ => measurable_const) 0
  have hcom : Commute V (X a) :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 vHat).1.commute _
  have hm (k : ℕ) : gaussianCovarianceFunctional C (X a * V^k) = 0 := by
    rw [hS, referenceUV_sourceInsertion_integral_eq_fourier L M (χ 0) _ continuous_const,
      Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [smul_mul_assoc, map_smul]
    change referenceUV_potentialFourier L _ p •
      gaussianCovarianceFunctional C (referenceDensityTorusDensityFourier L hL M (χ 0) p * V^k) = 0
    rw [referenceUV_bandMoment_modulated_densityFourier_eq_zero L hL M h (h+(n : ℤ)) P σ (χ 0) p k,
      smul_zero]
  have hz := oneMarkedCumulant_eq_zero_of_moments (d := 0) C a X V hX hcom hm
  have hCoordOne : (monomialBasis 0).coord u (1 : Algebra 0) = 1 := by
    change (monomialBasis 0).coord ∅ (1 : Algebra 0) = 1
    rw [← monomialBasis_empty 0]
    simp
  have hone (β : Fin 0 → Bool × Bool) (y : (Fin 0 ⊕ Fin 1) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u β
        (fun c x => J (referenceUV_positionFieldVector L hL M c.1 c.2 x)) φ y = 1 := by
    simp only [φ, referenceUV_exteriorCoefficientTest, Finset.prod_const_one, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have : Nonempty (Fin (r+1)) := ⟨a⟩
  have hp := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant (r := r) (q := 1)
    L hL M h n v hv χ φ (fun _ => continuous_const) u j J
    (fun β => by
      change Fin 0 → Bool × Bool at β
      change Measurable (referenceUV_exteriorCoefficientTest u β
        (fun c x => J (referenceUV_positionFieldVector L hL M c.1 c.2 x)) φ)
      rw [funext (hone β)]
      exact measurable_const)
    (fun β => ⟨1, by
      change Fin 0 → Bool × Bool at β
      intro y
      change (Fin 0 ⊕ Fin 1) → ℝ × ℝ at y
      change ‖referenceUV_exteriorCoefficientTest u β
        (fun c x => J (referenceUV_positionFieldVector L hL M c.1 c.2 x)) φ y‖ ≤ 1
      rw [hone β y, norm_one]⟩)
  have hW : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α M h n j
  have hw : W Set.univ = 0 := by
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ y, referenceUV_exteriorCoefficientTest u β
      (fun c x => J (referenceUV_positionFieldVector L hL M c.1 c.2 x)) φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n j]) =
      (((r.factorial : ℂ) * ((1 : ℕ).factorial : ℂ))⁻¹) *
        (monomialBasis 0).coord u (gaussianCovarianceJointCumulant C
          (fun i => referenceUV_externalSubstitution
            (0 : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace 0) (X i))) at hp
    simp only [hone, hz, map_zero, mul_zero] at hp
    rw [Fintype.sum_eq_single α (fun β hb => (hb (Subsingleton.elim β α)).elim)] at hp
    change (∫ᵛ y, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; W]) = 0 at hp
    simpa using hp
  have hw' := referenceUV_torusRestoredCoefficient_wrapped_eq_pinned (r := r) L hL v hv χ α M h n j j
  have huniv := congrArg (fun η : VectorMeasure Z ℂ => η Set.univ) hw'
  have hpos : referenceUV_positiveWrap L j = Set.univ := by
    ext x
    simp [referenceUV_positiveWrap, referenceUV_liftSign]
  change (referenceUV_wrappedCoefficientReanchor L j W) Set.univ = ((L : ℂ)^2 • μ) Set.univ at huniv
  change ((W.restrict (referenceUV_positiveWrap L j) -
    W.restrict (referenceUV_positiveWrap L j)ᶜ).map (referenceUV_wrapReanchor L j)) Set.univ =
      ((L : ℂ)^2 • μ) Set.univ at huniv
  rw [hpos, Set.compl_univ, VectorMeasure.restrict_univ, VectorMeasure.restrict_empty, sub_zero,
    VectorMeasure.map_apply _ (referenceUV_wrapReanchor_measurable L j) MeasurableSet.univ,
    Set.preimage_univ, hw] at huniv
  have hmass : μ Set.univ = 0 :=
    (mul_eq_zero.mp (by simpa [smul_apply, smul_eq_mul] using huniv.symm : (L : ℂ)^2 * μ Set.univ = 0)).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
  have hsupport := referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r) L hL v hv χ α M h n j
  have hzero (S : Set Z) (hS : (0 : Z) ∉ S) : μ S = 0 := by
    have hnull : μ.variation S = 0 := by
      apply measure_mono_null _ ((ae_iff (μ := μ.variation)).mp hsupport)
      intro x hx h
      apply hS
      suffices x = 0 by rwa [← this]
      funext i
      change x i = (0 : ℝ × ℝ)
      rwa [Subsingleton.elim i j]
    exact enorm_eq_zero.mp (le_antisymm ((μ.enorm_measure_le_variation S).trans_eq hnull) bot_le)
  change μ = 0
  ext S hS
  rw [zero_apply]
  by_cases h : (0 : Z) ∈ S
  · have he := μ.of_union disjoint_compl_right hS hS.compl
    rw [Set.union_compl_self, hmass, hzero Sᶜ (by simpa), add_zero] at he
    exact he.symm
  · exact hzero S h

/-- **, L5.** The scalar one-source measure of the modulated Gaussian
reference interaction is zero at each cutoff and bare-coupling order. -/
theorem gmt20WardModulatedTorusPotential_oneSourceScalar_eq_zero
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (σ : ℝ × ℝ) (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin 1 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 1) :
    referenceUV_torusCoefficient (r := r) L hL (gmt20WardModulatedTorusPotential P L σ)
      χ α M h n j = 0 := by
  have hs := referenceDensityModulatedSample_summable_of_gaussian P hP L (ne_of_gt hL) (-σ)
  exact referenceUV_torusCoefficient_oneSourceScalar_eq_zero_of_modulatedSample P σ r L hL M h n
    (gmt20WardModulatedTorusPotential P L σ) (referenceDensityFourierTorusFunction_continuous L _ hs)
    (gmt20WardModulatedTorusPotential_reflectedReadout P L hL σ hs) χ α j

/-- With no retained fields the same cancellation holds pointwise,
before testing or averaging the marked density position. -/
theorem referenceUV_torusOneMarkedCumulant_zero_of_modulatedSample
    (P : GMT20WardTorusParameters) (σ : ℝ × ℝ) (r : ℕ) (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hHat : referenceUV_potentialFourier L (v ∘ Neg.neg) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample P L))
    (ω : Bool) (z : ReferenceUVSquareTorus L) :
    referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v Fin.elim0 Fin.elim0
      (0 : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace 0) ω z = 0 := by
  classical
  let χ : Fin 1 → Bool := Fin.addCases (motive := fun _ : Fin (0+1) => Bool)
    (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω)
  let φ : Fin 1 → ℝ × ℝ → ℂ := Fin.addCases
    (motive := fun _ : Fin (0+1) => ℝ × ℝ → ℂ)
    (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun (_ : Fin 1) _ => 1)
  let J : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₐ[ℂ]
      GaussianExternalAlgebra _ 0 :=
    referenceUV_externalSubstitution (0 : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace 0)
  let a : Fin (r+1) := (finSumFinEquiv (m := r) (n := 1)) (.inr 0)
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let Y (i : Fin (r+1)) :=
    ∫ x, referenceUV_bareSpatialVertex L hL M v χ φ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 1 i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))
  let D := referenceUV_densityOnTorus L hL M ω z
  let X := Function.update Y a D
  let vHat := referenceDensityModulatedSample σ (gmt20WardPotentialSample P L)
  let V := referenceDensityTorusInteraction L hL M 1 vHat
  have hX (i : Fin (r+1)) (hi : i ≠ a) : X i = V := by
    rw [show X i = Y i from Function.update_of_ne hi D Y]
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := 1)).surjective i
    cases b with
    | inl b =>
      unfold Y V
      rw [referenceUV_bareSpatialVertex_integral_coupling_reflected L hL M v hv, hHat]
    | inr b => exact (hi (by rw [Subsingleton.elim b 0])).elim
  have ha : X a = D := Function.update_self a D Y
  have hcom : Commute V (X a) :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 vHat).1.commute _
  have hm (k : ℕ) : gaussianCovarianceFunctional C (X a * V^k) = 0 := by
    rw [ha]
    unfold D referenceUV_densityOnTorus
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [smul_mul_assoc, map_smul]
    change referenceUV_densityPhase L p z •
      gaussianCovarianceFunctional C (referenceDensityTorusDensityFourier L hL M ω p * V^k) = 0
    rw [referenceUV_bandMoment_modulated_densityFourier_eq_zero L hL M h (h+(n : ℤ)) P σ ω p k,
      smul_zero]
  have hz := oneMarkedCumulant_eq_zero_of_moments (d := 0) C a X V hX hcom hm
  unfold referenceUV_torusOneMarkedCumulant
  dsimp only
  change gaussianCovarianceJointCumulant C (Function.update (fun i => J (Y i)) a (J D)) = 0
  have he : (Function.update (fun i => J (Y i)) a (J D)) = fun i => J (X i) := by
    funext i
    by_cases hi : i = a
    · subst i
      simp only [Function.update_self, ha]
    · simp only [Function.update_of_ne hi, X]
  rw [he]
  exact hz

end TiltedIsing.Impl.RG
