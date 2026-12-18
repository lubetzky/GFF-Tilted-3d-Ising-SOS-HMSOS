-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFastPlaneTags
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedPolynomialReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedTorusParent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSectionLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticReadout

/-! # The complete plane correction with tags on the original fast primitives -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- Sum the original ordered quartic polynomials on the finite plane
section against the emitted exterior coordinate. The spatial restriction
is applied to every child of the carry, self and branching data. -/
@[expose] noncomputable def uvPlaneTaggedSectionPolynomial
    {ι : Type*} {m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (U : PhysicalT3PolynomialRaw ι) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (I : Finset (Fin (2*d))) :
    MvPolynomial (Option ι) ℂ :=
  let sectionU : PhysicalT3PolynomialRaw ι := fun w n α x =>
    if ∀ i, x i ∈ V then U w n α x else 0
  let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
    (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
      (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
  MvPolynomial.C ((Nat.factorial 4 : ℂ)⁻¹) *
    ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
      MvPolynomial.C (wedge α x) *
        physicalT3PolynomialPlaneQuartic F g sectionU
          (fun i => (α i, (x i).val)) (fun _ _ => 1)

/-- The exterior quartic coefficient of the original carry, self and branching
polynomials on a complete spatial section. Internal slots carry the tags of
their original fast insertions. The outgoing quartet is ordered and contributes
one exterior wedge and one divisor of (4!). -/
theorem uvQuarticPlane_taggedSectionCoeff
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder FieldOccurrence]
    {a b m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (fast : Matrix (Fin a) (Fin a) ℂ) (loc : HexVertex → Fin a)
    (lift : GeneratorSpace a →ₗ[ℂ] GeneratorSpace b)
    (P : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (label : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ) (sites : ℕ ≃ HexCoord)
    (J : JetKernel p) (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (V : Finset Pt) (cut R : ℕ) (hF : F.correction = uvPlaneCorrectionSection V cut R)
    (g : JetKernelOneStepPairingData p) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (hcut : Fintype.card (JetLeg × V) ≤ 2 * cut) (hfour : 4 ≤ 2 * cut)
    (I : Finset (Fin (2*d))) (hI : I.card = 4) {k : ℕ} (tags : Fin k → Option ι) :
    let U := physicalT3TaggedPlaneFastRaw fast loc lift P amp label orders sites J
    let Q := uvPlaneTaggedSectionPolynomial F.correction g U V ix emit I
    let read (t : Option ι → ℂ) r (_ : SourceWord) S :=
      (monomialBasis b).coord S (physicalT3PlaneFastTagLog fast loc lift P amp label r t)
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let corrections (t : Option ι → ℂ) :=
      ∑ r ∈ Finset.range (R + 1), (monomialBasis d).coord I (ExteriorAlgebra.map emit
        (vacuumPlanarSpatial_positivePart m
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E
            (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
              (physicalT3PlaneOuterRaw (J.smul (t none)) sites orders (read t) []))) (r+1))))
    let factorial : ℂ := ∏ j : Option ι,
      (((Finset.univ.filter (fun i => tags i = j)).card.factorial : ℕ) : ℂ)
    Q.coeff (physicalT3ChildTagCount tags) =
      factorial⁻¹ * iteratedFDeriv ℂ k corrections 0 (fun i => Pi.single (tags i) 1) := by
  intro U Q read C E corrections factorial
  let sectionU : PhysicalT3PolynomialRaw ι := fun w n α x =>
    if ∀ i, x i ∈ V then U w n α x else 0
  let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
    (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
      (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
  have hEval : (fun t => MvPolynomial.eval t Q) = corrections := by
    funext t
    let W := physicalT3PlaneOuterRaw (J.smul (t none)) sites orders (read t)
    let H (j : ℕ) := (PhysicalT2BulkHistory.state A V₀ j).1
    have hRaw (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
        MvPolynomial.eval t (sectionU [] n α x) = vacuumPlanarSpatialRestrict V W [] n α x := by
      by_cases hx : ∀ i, x i ∈ V
      · change MvPolynomial.eval t (if ∀ i, x i ∈ V then U [] n α x else 0) =
          if ∀ i, x i ∈ V then W [] n α x else 0
        rw [ite_eq_left hx, ite_eq_left hx]
        exact physicalT3_taggedPlaneFastRaw_eval fast loc lift P amp label orders sites J [] n α x t
      · simp only [sectionU, hx, ite_false, map_zero, vacuumPlanarSpatialRestrict]
    have hTerm (α : Fin 4 → JetLeg) (x : Fin 4 → V) :
        MvPolynomial.eval t (physicalT3PolynomialPlaneQuartic F.correction g sectionU
            (fun i => (α i, (x i).val)) (fun _ _ => 1)) =
          physicalT3PlanePrepared (physicalKernelChart A false) F H l g
            (vacuumPlanarSpatialRestrict V W) 0 [] 4 α (Subtype.val ∘ x) := by
      let outer : SourceWord → Raw := fun w n α x => MvPolynomial.eval t (sectionU w n α x)
      have hRead : MvPolynomial.eval t (physicalT3PolynomialPlaneQuartic F.correction g sectionU
          (fun i => (α i, (x i).val)) (fun _ _ => 1)) =
          physicalT3PlanePrepared (physicalKernelChart A false) F H l g outer 0 [] 4 α
            (Subtype.val ∘ x) := by
        simpa only [Finset.prod_const_one, one_mul, H, outer, Function.comp_def] using
          physicalT3_polynomialPlaneQuartic_eval A V₀ F l g sectionU
            (fun i => (α i, (x i).val)) (fun _ _ => 1) t
      have hSrc : outer [] = vacuumPlanarSpatialRestrict V W [] := funext fun n =>
        funext fun α => funext fun x => hRaw n α x
      have hNil {s : ℕ} (owner : Fin ([] : SourceWord).length → Fin s) (j : Fin s) :
          subword [] owner j = [] := rfl
      have hField : F.correction.field g outer [] =
          F.correction.field g (vacuumPlanarSpatialRestrict V W) [] := by
        funext n α x
        simp only [PhysicalT3PlaneShellCutoff.field, PhysicalT3PlaneShellCutoff.fieldDatum,
          physicalT3FiniteNativeContraction, allocate, hNil, hSrc]
      rw [hRead]
      have hLeft := physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction
        A V₀ F l g outer α (Subtype.val ∘ x)
      have hRight := physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction
        A V₀ F l g (vacuumPlanarSpatialRestrict V W) α (Subtype.val ∘ x)
      exact hLeft.trans ((congrArg (fun K : Raw => K 4 α (Subtype.val ∘ x)) hField).trans hRight.symm)
    change MvPolynomial.eval t (MvPolynomial.C ((Nat.factorial 4 : ℂ)⁻¹) *
      ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V, MvPolynomial.C (wedge α x) *
        physicalT3PolynomialPlaneQuartic F.correction g sectionU
          (fun i => (α i, (x i).val)) (fun _ _ => 1)) = _
    simp only [map_mul, map_sum, MvPolynomial.eval_C, hTerm]
    simp_rw [mul_comm (wedge _ _)]
    exact uvQuarticParent_planeReadback_of_completeSection A V₀ F l V cut R hF g
      (J.smul (t none)) sites orders (read t) ix emit hcut hfour I hI
  rw [← hEval]
  exact (physicalT3_taggedPolynomial_iteratedFDeriv_eq_coeff Q tags).symm

end TiltedIsing.Impl.RG.Packet3
