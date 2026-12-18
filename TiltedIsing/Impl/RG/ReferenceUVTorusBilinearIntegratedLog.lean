-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPositionIntegral
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareInsertionReadout
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Full-cell logarithmic integrals for general bilinears

The interaction and each unit insertion are independently integrated.
The result keeps the signed, connected Fourier coefficient on the same torus.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem bilinear_source_insertion
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (x : ReferenceUVBarePositions r q) (i : Fin q) :
    (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
      (referenceUV_bilinearFourierField L hL M χ x) (Fin.natAdd r i) =
        referenceUV_bilinearOnTorus L hL M (χ i).1 (χ i).2
          (referenceUV_toSquareTorus L (x (referenceUV_bareSource i))) := by
  have hi : ¬ (Fin.natAdd r i).val < r := by simp
  have hdeg : referenceUV_bareDegree r q (Fin.natAdd r i) = 2 := ite_eq_right hi
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  have hfield (j : Fin 2) :
      referenceUV_bilinearFourierField L hL M χ x (e ⟨Fin.natAdd r i, Fin.cast hdeg.symm j⟩) =
        referenceUV_positionFieldVector L hL M (if j = 0 then (χ i).1 else (χ i).2)
          (decide (j.val % 2 = 0)) (x (referenceUV_bareSource i)) := by
    let z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) :=
      ⟨Fin.natAdd r i, Fin.cast hdeg.symm j⟩
    change referenceUV_positionFieldVector L hL M (referenceUV_bilinearChirality χ (e.symm (e z)))
      (decide ((e.symm (e z)).2.val % 2 = 0)) (x (referenceUV_bareSite (e.symm (e z)))) = _
    rw [e.symm_apply_apply]
    have hx : (⟨r+(Fin.natAdd r i).val, by omega⟩ : Fin (2*r+q)) = referenceUV_bareSource i := by
      apply Fin.ext
      simp [referenceUV_bareSource, two_mul, Nat.add_assoc]
    have hindex : (⟨(Fin.natAdd r i).val-r, by omega⟩ : Fin q) = i := by
      apply Fin.ext
      simp
    have hj : j.val = 0 ↔ j = 0 := by
      change j.val = (0 : Fin 2).val ↔ j = 0
      exact Fin.ext_iff.symm
    simp only [z, referenceUV_bilinearChirality, referenceUV_bareSite, hi, dite_false,
      Fin.val_cast, hindex, hx, hj]
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, List.map_ofFn, Function.comp_def]
  change (List.ofFn (fun j : Fin (referenceUV_bareDegree r q (Fin.natAdd r i)) =>
    ExteriorAlgebra.ι ℂ (referenceUV_bilinearFourierField L hL M χ x
      (e ⟨Fin.natAdd r i,j⟩)))).prod = _
  rw [bareWord_ofFn_cast hdeg, ← referenceUV_positionProbe_bilinear]
  simp only [hfield, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  norm_num [Fin.succ, referenceUV_positionFieldVector, psiB, psiW, blackVector, whiteVector]

private theorem bilinear_coupling_insertion
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (x : ReferenceUVBarePositions r q) (i : Fin r) :
    (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
      (referenceUV_bilinearFourierField L hL M χ x) (Fin.castAdd q i) =
      referenceUV_positionDensity L hL M false (x (referenceUV_barePair i 0)) *
        referenceUV_positionDensity L hL M true (x (referenceUV_barePair i 1)) := by
  rw [← referenceUV_bareFourier_coupling_insertion L hL M (fun _ : Fin q => false) x i]
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext j
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  let s : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) := ⟨Fin.castAdd q i,j⟩
  change ExteriorAlgebra.ι ℂ (referenceUV_bilinearFourierField L hL M χ x (e s)) =
    ExteriorAlgebra.ι ℂ (referenceUV_bareFourierField L hL M (fun _ => false) x (e s))
  unfold referenceUV_bilinearFourierField referenceUV_bareFourierField
  change ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M
      (referenceUV_bilinearChirality χ (e.symm (e s))) _ _) =
    ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M
      (referenceUV_bareChirality (fun _ => false) (e.symm (e s))) _ _)
  rw [e.symm_apply_apply]
  simp only [referenceUV_bilinearChirality, referenceUV_bareChirality,
    show (Fin.castAdd q i).val < r from i.isLt, s, dite_true]

/-- The pointwise word is the usual quartic on the interaction block and
the mixed torus insertion on the source block. -/
@[expose] noncomputable def referenceUV_bilinearSpatialVertex {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) :
    (i : Fin r ⊕ Fin q) → (referenceUV_bareVertexSites i → ℝ × ℝ) →
      Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))
  | .inl _, z => v (referenceUV_toSquareTorus L (z (0 : Fin 2) - z (1 : Fin 2))) •
      (referenceUV_positionDensity L hL M false (z (0 : Fin 2)) *
        referenceUV_positionDensity L hL M true (z (1 : Fin 2)))
  | .inr i, z => referenceUV_bilinearOnTorus L hL M (χ i).1 (χ i).2
      (referenceUV_toSquareTorus L (z ()))

private theorem bilinearSpatialVertex_eq_slotInsertion {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (x : ReferenceUVBarePositions r q) (i : Fin r ⊕ Fin q) :
    referenceUV_bilinearSpatialVertex L hL M v χ i (referenceUV_barePositionByVertex x i) =
      referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) i (referenceUV_barePositionByVertex x i) •
        (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
          (referenceUV_bilinearFourierField L hL M χ x) (finSumFinEquiv i) := by
  cases i with
  | inl i =>
    rw [show finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin q) = Fin.castAdd q i from rfl,
      bilinear_coupling_insertion]
    simp [referenceUV_bilinearSpatialVertex, referenceUV_bareSpatialVertexWeight,
      referenceUV_barePositionByVertex]
  | inr i =>
    rw [show finSumFinEquiv (Sum.inr i : Fin r ⊕ Fin q) = Fin.natAdd r i from rfl,
      bilinear_source_insertion]
    simp [referenceUV_bilinearSpatialVertex, referenceUV_bareSpatialVertexWeight,
      referenceUV_barePositionByVertex]

set_option backward.isDefEq.respectTransparency false in
private theorem bilinear_continuous (L : ℝ) (hL : 0 < L) (M : ℕ) (ω ω' : Bool) :
    Continuous (referenceUV_bilinearOnTorus L hL M ω ω') := by
  unfold referenceUV_bilinearOnTorus
  apply continuous_finsetSum
  intro p _
  have hp : Continuous (referenceUV_densityPhase L p) := by
    unfold referenceUV_densityPhase
    fun_prop
  exact hp.smul continuous_const

set_option backward.isDefEq.respectTransparency false in
private theorem bilinearSpatialVertex_integrable {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (i : Fin r ⊕ Fin q) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable (referenceUV_bilinearSpatialVertex L hL M v χ i)
      (Measure.pi fun _ : referenceUV_bareVertexSites i => m) := by
  intro m
  cases i with
  | inl i =>
    have hρ (ω : Bool) : Continuous (referenceUV_positionDensity L hL M ω) := by
      letI : Fact (0 < L) := ⟨hL⟩
      rw [show referenceUV_positionDensity L hL M ω =
        fun x => referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) from
          funext (positionDensity_eq_densityOnTorus L hL M ω)]
      exact (referenceUV_densityOnTorus_continuous L hL M ω).comp
        (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd))
    have hQ : Continuous (referenceUV_toSquareTorus L) :=
      ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)
    have hc : Continuous (referenceUV_bilinearSpatialVertex L hL M v χ (.inl i : Fin r ⊕ Fin q)) :=
      ((hv.comp hQ).comp ((continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2)))).smul
        (((hρ false).comp (continuous_apply (0 : Fin 2))).mul
          ((hρ true).comp (continuous_apply (1 : Fin 2))))
    dsimp only [m]
    rw [← Measure.restrict_pi_pi]
    exact hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  | inr i =>
    have hc : Continuous (referenceUV_bilinearSpatialVertex L hL M v χ (.inr i : Fin r ⊕ Fin q)) := by
      apply (bilinear_continuous L hL M (χ i).1 (χ i).2).comp
      exact (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)).comp (continuous_apply ())
    dsimp only [m]
    rw [← Measure.restrict_pi_pi]
    exact hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem bilinearSpatialVertex_integral {r q : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : ReferenceUVBilinearChiralities q) (i : Fin r ⊕ Fin q) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (∫ z, referenceUV_bilinearSpatialVertex L hL M v χ i z
      ∂(Measure.pi fun _ : referenceUV_bareVertexSites i => m)) =
      Sum.elim
        (fun _ : Fin r => referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v))
        (fun k : Fin q => ((L : ℂ)^2) • referenceUV_bilinearFourier L hL M (χ k).1 (χ k).2 0) i := by
  intro m
  cases i with
  | inl i =>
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
      _ = _ := referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_of_even L M v hv hev
  | inr i =>
    let B := referenceUV_bilinearOnTorus L hL M (χ i).1 (χ i).2
    let Q := referenceUV_toSquareTorus L
    change (∫ z : Unit → ℝ × ℝ, (B ∘ Q) (z ()) ∂(Measure.pi fun _ => m)) = _
    calc
      _ = ∫ x, (B ∘ Q) x ∂m :=
        (measurePreserving_piUnique (fun _ : Unit => m)).integral_comp' (B ∘ Q)
      _ = _ := ?_
    have hQ := referenceUV_squareCell_measurePreserving L
    change MeasurePreserving Q m volume at hQ
    have hm : AEStronglyMeasurable B (m.map Q) := by
      rw [hQ.map_eq]
      exact (bilinear_continuous L hL M (χ i).1 (χ i).2).aestronglyMeasurable
    calc
      _ = ∫ z, B z ∂m.map Q := (integral_map hQ.measurable.aemeasurable hm).symm
      _ = _ := by
        rw [hQ.map_eq]
        exact referenceUV_integral_bilinearOnTorus L hL M (χ i).1 (χ i).2

set_option backward.isDefEq.respectTransparency false in
/-- The actual mixed Fourier cumulant is the full-cell integral of the signed
selected logs. Both the mixed source and the quartic use their original
torus normalizations. -/
theorem referenceUV_bilinearFourierCumulant_eq_fullCell_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : ReferenceUVBilinearChiralities q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
    let X := Sum.elim
      (fun _ : Fin r => referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v))
      (fun k : Fin q => ((L : ℂ)^2) • referenceUV_bilinearFourier L hL M (χ k).1 (χ k).2 0)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let E := fun x i => P (referenceUV_bilinearFourierField L hL M χ x i)
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X (e.symm i)))) =
      ∫ x, referenceUV_barePotentialDensity L v x *
        ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
          (referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j).logDensity L hL M h n x
        ∂Measure.pi (fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2))) := by
  intro e X C E
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+q) => Measure.pi (fun _ : ReferenceUVBareFinVertexSites r q i => m)
  let B := referenceUV_bilinearSpatialVertex (r := r) L hL M v χ
  let p : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →L[ℂ]
      GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  let F := fun (i : Fin (r+q)) (z : ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) => p (B (e.symm i) z)
  let D := fun (z : ∀ i, ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) =>
    gaussianCovarianceJointCumulant C (fun i => F i (z i))
  let read : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord u).toContinuousLinearMap
  have hB (i : Fin (r+q)) : Integrable (B (e.symm i)) (μ i) :=
    bilinearSpatialVertex_integrable L hL M v hv χ (e.symm i)
  have hd := referenceUV_gaussianCumulant_integrable_integral_pi μ C F
    (fun i => p.integrable_comp (hB i))
  have hF (i : Fin (r+q)) : (∫ z, F i z ∂μ i) = p (X (e.symm i)) := by
    change (∫ z, p (B (e.symm i) z) ∂μ i) = _
    exact (p.integral_comp_comm (hB i)).trans
      (congrArg p (bilinearSpatialVertex_integral L hL M v hv hev χ (e.symm i)))
  have hC : (∫ z, D z ∂Measure.pi μ) = gaussianCovarianceJointCumulant C (fun i => p (X (e.symm i))) := by
    change (∫ z, gaussianCovarianceJointCumulant C (fun i => F i (z i)) ∂Measure.pi μ) = _
    rw [hd.2]
    simp only [hF]
  let G := referenceUV_barePositionByFinVertex (r := r) (q := q)
  have hG : MeasurePreserving G (Measure.pi fun _ : Fin (2*r+q) => m) (Measure.pi μ) :=
    referenceUV_barePositionByFinVertex_measurePreserving m
  change read (gaussianCovarianceJointCumulant C (fun i => p (X (e.symm i)))) = _
  rw [← hC, ← read.integral_comp_comm hd.1]
  have hmap : (∫ z, read (D z) ∂Measure.pi μ) =
      ∫ x, read (D (G x)) ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
    rw [← hG.map_eq]
    exact integral_map hG.measurable.aemeasurable
      (hG.map_eq.symm ▸ (read.integrable_comp hd.1).aestronglyMeasurable)
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with x
  let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let V := referenceUV_bilinearFourierField (r := r) L hL M χ
  let Z := fun i => referenceUV_externalSubstitution P (A.insertion (V x) i)
  let a := fun i => referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) (e.symm i) (G x i)
  have hlocal (i : Fin (r+q)) : F i (G x i) = a i • Z i := by
    have hw := bilinearSpatialVertex_eq_slotInsertion L hL M v χ x (e.symm i)
    change B (e.symm i) (G x i) = a i • A.insertion (V x) (e (e.symm i)) at hw
    rw [e.apply_symm_apply] at hw
    change p (B (e.symm i) (G x i)) = a i • p (A.insertion (V x) i)
    rw [hw, map_smul]
  have ha : (∏ i, a i) = referenceUV_barePotentialDensity L v x := by
    rw [← Equiv.prod_comp e a, Fintype.prod_sum_type]
    have hh (i : Fin r ⊕ Fin q) :
        a (e i) = referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) i
          (referenceUV_barePositionByVertex x i) := by
      change referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) (e.symm (e i))
        (referenceUV_barePositionByVertex x (e.symm (e i))) = _
      rw [e.symm_apply_apply]
    simp only [hh, referenceUV_bareSpatialVertexWeight, Finset.prod_const_one, mul_one,
      referenceUV_barePotentialDensity, referenceUV_barePositionByVertex,
      referenceUV_bareVertexSiteEquiv_interaction]
  rw [← referenceUV_bilinearCumulant_coord_eq_selectedLogs_of_substitution L hL v χ M h n u j P x]
  change read (gaussianCovarianceJointCumulant C (fun i => F i (G x i))) =
    referenceUV_barePotentialDensity L v x * read (gaussianCovarianceJointCumulant C Z)
  simp_rw [hlocal]
  rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian,
    MultilinearMap.map_smul_univ, map_smul, ha, smul_eq_mul]

end TiltedIsing.Impl.RG
