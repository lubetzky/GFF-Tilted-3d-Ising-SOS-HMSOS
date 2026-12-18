-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareInsertionReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareVertexIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusSpatialLog
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Spatial vertex readout of the common-carrier shell log

Each coupling or source vertex is integrated over its own position
slots. Coupling and source factors multiply the ordered insertion
before applying the Gaussian cumulant.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The unweighted position-space density word of one bare vertex. -/
@[expose] noncomputable def referenceUV_bareSpatialDensityWord {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool) :
    (i : Fin r ⊕ Fin q) → (referenceUV_bareVertexSites i → ℝ × ℝ) →
      Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))
  | .inl _, z => referenceUV_positionDensity L hL M false (z (0 : Fin 2)) *
      referenceUV_positionDensity L hL M true (z (1 : Fin 2))
  | .inr i, z => referenceUV_positionDensity L hL M (χ i) (z ())

/-- The potential factor or source test associated to one bare vertex. -/
@[expose] noncomputable def referenceUV_bareSpatialVertexWeight {r q : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (φ : Fin q → ℝ × ℝ → ℂ) :
    (i : Fin r ⊕ Fin q) → (referenceUV_bareVertexSites i → ℝ × ℝ) → ℂ
  | .inl _, z => v (referenceUV_toSquareTorus L (z (0 : Fin 2) - z (1 : Fin 2)))
  | .inr i, z => φ i (z ())

/-- A bare vertex on the full spatial chart, including the interaction
potential or the source test at the appropriate sites. -/
@[expose] noncomputable def referenceUV_bareSpatialVertex {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (i : Fin (r+q))
    (z : ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  let k := (finSumFinEquiv (m := r) (n := q)).symm i
  referenceUV_bareSpatialVertexWeight L v φ k z • referenceUV_bareSpatialDensityWord L hL M χ k z

private theorem referenceUV_bareSpatialDensityWord_eq_slotInsertion {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q) (i : Fin r ⊕ Fin q) :
    referenceUV_bareSpatialDensityWord L hL M χ i (referenceUV_barePositionByVertex x i) =
      (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
        (referenceUV_bareFourierField L hL M χ x) (finSumFinEquiv i) := by
  cases i with
  | inl j =>
    simpa [referenceUV_bareSpatialDensityWord, referenceUV_barePositionByVertex] using
      (referenceUV_bareFourier_coupling_insertion L hL M χ x j).symm
  | inr j =>
    simpa [referenceUV_bareSpatialDensityWord, referenceUV_barePositionByVertex] using
      (referenceUV_bareFourier_source_insertion L hL M χ x j).symm

set_option backward.isDefEq.respectTransparency false in
/-- The full-cell position integral for the common-carrier formal shell
step uses the actual bare density words. The full-label coefficient
here corresponds to polarized coupling and source insertions. -/
theorem referenceUV_torusShellStep_coord_eq_barePositionIntegral
    {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (k : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (φ : Fin q → ℝ × ℝ → ℂ) (u : Finset (Fin (2*d)))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    let X := fun i => ∫ z, B i z ∂μ i
    (∀ i, Integrable (B i) (μ i)) →
    ∀ heven : ∀ i, GrassmannEven (X i),
      let W := referenceUV_formalSourceLog
        (referenceUV_torusPartitionSeries L hL k (h+(n : ℤ)) M LinearMap.id X heven)
      let S := referenceUV_formalSourceShellStep
        (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom W
      (monomialBasis d).coord u
        (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) S : Algebra.even d) =
        ∫ x, (referenceUV_barePotentialDensity L v x *
          ∏ i, φ i (x (referenceUV_bareSource i))) *
          referenceUV_bareFourierCumulantCoord L hL χ M h n u
            (fun z j => P (referenceUV_bareFourierField L hL M χ z j)) x
          ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
  intro m μ B X hB heven W S
  let F := fun i z => referenceUV_externalSubstitution P (B i z)
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let G := referenceUV_barePositionByFinVertex (r := r) (q := q)
  let D := fun (z : ∀ i, ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) =>
    gaussianCovarianceJointCumulant C (fun i => F i (z i))
  let read : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord u).toContinuousLinearMap
  let p : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →L[ℂ]
      GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hF (i : Fin (r+q)) : Integrable (F i) (μ i) := p.integrable_comp (hB i)
  have hD : Integrable D (Measure.pi μ) :=
    (referenceUV_gaussianCumulant_integrable_integral_pi μ C F hF).1
  have hG : MeasurePreserving G (Measure.pi fun _ : Fin (2*r+q) => m) (Measure.pi μ) :=
    referenceUV_barePositionByFinVertex_measurePreserving m
  have hlog := referenceUV_torusShellStep_eq_spatialCumulantIntegral L hL h k (h+(n : ℤ)) M
    P μ B hB heven
  change read (coeff (referenceUV_labelIndex Finset.univ) S : Algebra.even d) = _
  rw [hlog, ← read.integral_comp_comm hD]
  have hmap : (∫ z, read (D z) ∂Measure.pi μ) =
      ∫ x, read (D (G x)) ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
    rw [← hG.map_eq]
    exact integral_map hG.measurable.aemeasurable
      (hG.map_eq.symm ▸ (read.integrable_comp hD).aestronglyMeasurable)
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with x
  rw [referenceUV_bareFourierCumulantCoord_of_substitution]
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let Z := fun i => referenceUV_externalSubstitution P
    (A.insertion (referenceUV_bareFourierField L hL M χ x) i)
  let a := fun i => referenceUV_bareSpatialVertexWeight L v φ (e.symm i) (G x i)
  have hlocal (i : Fin (r+q)) : F i (G x i) = a i • Z i := by
    have hw := referenceUV_bareSpatialDensityWord_eq_slotInsertion L hL M χ x (e.symm i)
    change referenceUV_bareSpatialDensityWord L hL M χ (e.symm i) (G x i) = _ at hw
    have hm : finSumFinEquiv (e.symm i) = i := e.apply_symm_apply _
    rw [hm] at hw
    change referenceUV_externalSubstitution P (a i • _) = _
    rw [hw, map_smul]
  have ha : (∏ i, a i) = referenceUV_barePotentialDensity L v x *
      ∏ i, φ i (x (referenceUV_bareSource i)) := by
    rw [← Equiv.prod_comp e a, Fintype.prod_sum_type]
    unfold referenceUV_barePotentialDensity
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      change referenceUV_bareSpatialVertexWeight L v φ (e.symm (e (.inl j)))
        (referenceUV_barePositionByVertex x (e.symm (e (.inl j)))) = _
      rw [e.symm_apply_apply]
      simp [referenceUV_bareSpatialVertexWeight, referenceUV_barePositionByVertex]
    · apply Finset.prod_congr rfl
      intro j _
      change referenceUV_bareSpatialVertexWeight L v φ (e.symm (e (.inr j)))
        (referenceUV_barePositionByVertex x (e.symm (e (.inr j)))) = _
      rw [e.symm_apply_apply]
      simp [referenceUV_bareSpatialVertexWeight, referenceUV_barePositionByVertex]
  change read (gaussianCovarianceJointCumulant C (fun i => F i (G x i))) =
    _ * read (gaussianCovarianceJointCumulant C Z)
  simp_rw [hlocal]
  rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian,
    MultilinearMap.map_smul_univ, map_smul, ha, smul_eq_mul]

/-- The finite Fourier vector of a lifted position is continuous. -/
theorem referenceUV_positionFieldVector_continuous
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω black : Bool) :
    Continuous (referenceUV_positionFieldVector L hL M ω black) := by
  unfold referenceUV_positionFieldVector
  apply continuous_finsetSum
  intro l _
  have hphase : Continuous (fun z : ℝ × ℝ =>
      referenceUV_positionProbe L hL M ω z l) := by
    unfold referenceUV_positionProbe
    dsimp only
    split_ifs
    · unfold referenceDensityTorusRawFourierPhase
      fun_prop
    · exact continuous_const
  have hpos : Continuous (fun z : ℝ × ℝ => if black then z else -z) := by
    cases black
    · exact continuous_neg
    · exact continuous_id
  exact (hphase.comp hpos).smul continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- The independently tested bare vertices are integrable on the full
cell and their integrated values lie in the even algebra. -/
theorem referenceUV_bareSpatialVertex_integrable_even {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i)) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    ∀ i, Integrable (B i) (μ i) ∧ GrassmannEven (∫ z, B i z ∂μ i) := by
  intro m μ B i
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let N := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  have hρ (ω : Bool) : Continuous (referenceUV_positionDensity L hL M ω) := by
    let I : GeneratorSpace N →L[ℂ] Algebra N := (ExteriorAlgebra.ι ℂ).toContinuousLinearMap
    have hm := (I.continuous.comp (referenceUV_positionFieldVector_continuous L hL M ω true)).mul
      (I.continuous.comp (referenceUV_positionFieldVector_continuous L hL M ω false))
    have heq : referenceUV_positionDensity L hL M ω = fun z =>
        I (referenceUV_positionFieldVector L hL M ω true z) *
          I (referenceUV_positionFieldVector L hL M ω false z) := by
      funext z
      change _ = ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M ω true z) *
        ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M ω false z)
      simp [referenceUV_positionDensity, referenceUV_positionFieldVector, referenceUV_colourLinear,
        Module.Basis.constr_apply_fintype]
    exact heq.symm ▸ hm
  have hEvenρ (ω : Bool) (z : ℝ × ℝ) :
      GrassmannEven (referenceUV_positionDensity L hL M ω z) := by
    unfold referenceUV_positionDensity
    apply grassmannEven_of_mem_exteriorPower (k := 1+1) (by decide)
    apply SetLike.mul_mem_graded
    · simpa only [ExteriorAlgebra.exteriorPower, pow_one] using
        LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ)
          (referenceUV_colourLinear blackVector (referenceUV_positionProbe L hL M ω z))
    · simpa only [ExteriorAlgebra.exteriorPower, pow_one] using
        LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ)
          (referenceUV_colourLinear whiteVector (referenceUV_positionProbe L hL M ω (-z)))
  have hword (j : Fin r ⊕ Fin q) :
      Continuous (referenceUV_bareSpatialDensityWord L hL M χ j) := by
    cases j with
    | inl j =>
      exact ((hρ false).comp (continuous_apply (0 : Fin 2))).mul
        ((hρ true).comp (continuous_apply (1 : Fin 2)))
    | inr j => exact (hρ (χ j)).comp (continuous_apply ())
  have hevenWord (j : Fin r ⊕ Fin q) (z : referenceUV_bareVertexSites j → ℝ × ℝ) :
      GrassmannEven (referenceUV_bareSpatialDensityWord L hL M χ j z) := by
    cases j with
    | inl j => exact (hEvenρ false _).mul (hEvenρ true _)
    | inr j => exact hEvenρ (χ j) _
  have hw (j : Fin r ⊕ Fin q) : Continuous (referenceUV_bareSpatialVertexWeight L v φ j) := by
    cases j with
    | inl j =>
      apply hv.comp
      have hquot : Continuous (referenceUV_toSquareTorus L) :=
        ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd)
      exact hquot.comp ((continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2)))
    | inr j => exact (hφ j).comp (continuous_apply ())
  have hB : Continuous (B i) := (hw (e.symm i)).smul (hword (e.symm i))
  have hi : Integrable (B i) (μ i) := by
    dsimp only [μ, m]
    rw [← Measure.restrict_pi_pi]
    exact hB.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  refine ⟨hi, (grassmannEven_iff_parityMap _).mpr ?_⟩
  let p : Algebra N →L[ℂ] Algebra N := (parityMap (GeneratorSpace N)).toLinearMap.toContinuousLinearMap
  change p (∫ z, B i z ∂μ i) = _
  rw [← p.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with z
  exact (grassmannEven_iff_parityMap _).mp
    ((hevenWord (e.symm i) z).smul (referenceUV_bareSpatialVertexWeight L v φ (e.symm i) z))

set_option backward.isDefEq.respectTransparency false in
/-- The polarized shell coefficient of the actual spatial bare vertices
is the finite integrated sum of their retained selections and signed
contraction histories, with the ordinary coupling and source factorials. -/
theorem referenceUV_torusShellStep_coord_eq_bareMarkedIntegrals
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (k : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    let X := fun i => ∫ z, B i z ∂μ i
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let heven : ∀ i, GrassmannEven (X i) := fun i => (H i).2
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k (h+(n : ℤ)) M LinearMap.id X heven)
    let S := referenceUV_formalSourceShellStep
      (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom W
    let b := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
    let E := fun z i => P (referenceUV_bareFourierField L hL M χ z i)
    let A := fun s : {s // s ∈ referenceUV_bareSelections r q u.card} =>
      referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    let T := fun x : ReferenceUVBarePositions r q =>
      referenceUV_barePotentialDensity L v x * ∏ i, φ i (x (referenceUV_bareSource i))
    b * (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) S : Algebra.even d) =
      b * ∑ s, ∑ D ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories D.toList
        (A s).occurrences.blackVertex (A s).occurrences.whiteVertex,
          ∫ x, T x * (A s).markedDensity L hL M h n D H x
            ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
  intro m μ B X H heven W S b E A T
  have hB (i : Fin (r+q)) : Integrable (B i) (μ i) := (H i).1
  refine congrArg (b * ·) ?_
  refine (referenceUV_torusShellStep_coord_eq_barePositionIntegral L hL M h n k v χ φ u P
    hB heven).trans ?_
  have hE (i : ReferenceUVBareSlot r q) : Continuous (fun x => E x i) := by
    apply P.toContinuousLinearMap.continuous.comp
    exact (referenceUV_positionFieldVector_continuous L hL M _ _).comp (continuous_apply _)
  have hT : Continuous T := by
    apply Continuous.mul
    · unfold referenceUV_barePotentialDensity
      apply continuous_finsetProd
      intro i _
      apply hv.comp
      apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
      exact (continuous_apply _).sub (continuous_apply _)
    · exact continuous_finsetProd _ fun i _ => (hφ i).comp (continuous_apply _)
  exact referenceUV_bareFourierCumulant_fullCell_integral_eq_markedIntegrals L hL v χ M h n u E
    hE j T hT

end TiltedIsing.Impl.RG
