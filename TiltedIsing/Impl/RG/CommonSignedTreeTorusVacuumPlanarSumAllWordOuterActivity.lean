-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSectionLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterParity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterRawPolynomial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowCompensator
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOuterInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterLog
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowReadout
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # The outer activity gives the actual ordered correction input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ContDiff ENNReal FirstSourceGaussianBanach

noncomputable local instance allWordOuterActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordOuterActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The original finite sum of sourced site vertices is analytic in the
independently labelled amplitudes. -/
theorem allWord_outerInsertion_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge)
    (W : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (t : Fin q → ℂ) :
    AnalyticAt ℂ (fun s => ∑ P ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e s) P) t := by
  classical
  apply Finset.analyticAt_fun_sum
  intro P _
  have ha := physicalT3PlanarLabelledWindowAmplitude_analyticAt D β ξ w e P t
  let y : Algebra n := ((vacuumBarePlanarWords (fun _ : Fin 1 => P) 0).map fun x =>
    ExteriorAlgebra.ι ℂ (if x.2 then whiteVector (loc x) else blackVector (loc x))).prod
  let L : ℂ →L[ℂ] Algebra n := (LinearMap.id.smulRight y).toContinuousLinearMap
  exact (L.analyticAt _).comp ha

/-- The actual finite Grassmann insertion with one source variable
per occurrence in the ordered word. -/
@[expose] noncomputable def allWordPlanarWindowPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (A : Fin q → ℂ) : Algebra n :=
  NormedSpace.exp (∑ P ∈ vacuumPlanarWindowInputs window,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e A) P)

/-- All original endpoint words have even length, so the same window
polynomial belongs to the even algebra used in the finite cutoff identity. -/
theorem allWordPlanarWindowPolynomial_even
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (A : Fin q → ℂ) :
    GrassmannEven (allWordPlanarWindowPolynomial D β ξ w e window loc A) := by
  let V := ∑ P ∈ vacuumPlanarWindowInputs window,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e A) P
  let H : Algebra n →ₐ[ℂ] Algebra n := parityMap (GeneratorSpace n)
  have hH : Continuous H := H.toLinearMap.continuous_of_finiteDimensional
  let i (x : HexVertex) : Algebra n :=
    ExteriorAlgebra.ι ℂ (if x.2 then whiteVector (loc x) else blackVector (loc x))
  have hi (x : HexVertex) : H (i x) = -(i x) := by
    unfold H i parityMap
    rw [ExteriorAlgebra.map_apply_ι]
    simp
  have hp (l : List (HexVertex × HexVertex)) :
      H (((l.flatMap (fun t => [t.1,t.2])).map i).prod) =
        ((l.flatMap (fun t => [t.1,t.2])).map i).prod := by
    induction l with
    | nil => exact map_one H
    | cons t l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, hi, neg_mul_neg, ih]
  have hV : H V = V := by
    unfold V
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro P _
    unfold vacuumPlanarWindowInput
    rw [map_smul]
    exact congrArg (_ • ·) (hp P.edges.toList)
  rw [grassmannEven_iff_parityMap]
  change H (NormedSpace.exp V) = NormedSpace.exp V
  let vacuumPlanarRationalAlgebra : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp H hH V
  rw [hV] at h
  exact h

/-- The actual projected outer orders, expressed in the complete ordered
input format of the correction. The compensator is present once in the
empty source word. Each nonempty labelled subword has the signed outer
window coefficient. -/
theorem allWord_outerActivity_hasSum_of_outputBounds
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {q : ℕ} (e : Fin q → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (hV : ∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) (cut : ℕ)
    (hcut : Fintype.card (Fin 2 × V) ≤ cut) (hcut₂ : 2 ≤ cut)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 c.val
          (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U)
    {R : ℝ} (hR : 0 < R) (hsum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm
      (fun S b => movingFirstStepMarkedWindowCoefficient Q K L M sites z S b
        (W.image firstTreePatchVertexEquiv)) a c ρ < ⊤)
    (w : SourceWord) (slots : Fin w.length → Fin q) (hslots : ∀ i, e (slots i) = w.get i) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let g := vacuumPlanarSpatial_jetGenerator ix
    let project := (vacuumPlanarSpatial_outerSubstitution V p g).comp
      (initialEndpoint_windowGeneratorMap sites d)
    let lift := project.comp (firstStepGaussianLinearGeneratorMap B A)
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod lift)).toLinearMap
    let X (t : Fin q → ℂ) := ∑ x ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t) x
    let F (r : ℕ) (t : Fin q → ℂ) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E (X t)) (r+1))
    let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    let jw := bilinearForm m (vacuumPlanarSpatial_windowCompensator P V ix)
    let W' := W.image firstTreePatchVertexEquiv
    let k S := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let mk S b := movingFirstStepMarkedWindowCoefficient Q K L M sites z S b W'
    let Y := vacuumPlanarSpatial_outerWindowRaw k mk J
    HasSum (fun r => (w.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ w.length (F r) 0 (fun i => Pi.single (slots i) 1) +
        if w = [] ∧ r = 0 then jw else 0)
      (vacuumPlanarSpatial_rawPolynomial V cut ix (vacuumPlanarSpatialRestrict V Y w)) := by
  classical
  intro site fast B A g project lift E X F J jw W' k mk Y
  let lift₀ := firstStepGaussianLinearGeneratorMap B A
  let E₀ := (externalCovarianceFunctional fast).comp
    (ExteriorAlgebra.map (LinearMap.id.prod lift₀)).toLinearMap
  let ℓ (r : ℕ) (t : Fin q → ℂ) := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries E₀ (X t)) (r+1)
  let S := vacuumPlanarSpatial_outerSubstitution V p g
  let B₀ := initialEndpoint_windowGeneratorMap sites d
  let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
  let G : Algebra d →L[ℂ] Algebra m := ((vacuumPlanarSpatial_positivePart m).comp
    (ExteriorAlgebra.map project).toLinearMap).toContinuousLinearMap
  have hF (r : ℕ) : F r = G ∘ ℓ r := by
    funext t
    exact congrArg (vacuumPlanarSpatial_positivePart m)
      (vacuumPlanarSpatial_outerLogCoeff_map fast lift₀ project (X t) (r+1)).symm
  have ha : AnalyticAt ℂ X 0 := by
    exact allWord_outerInsertion_analyticAt D β ξ K.weights e W loc 0
  have hDeriv (r : ℕ) : (w.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ w.length (F r) 0 (fun i => Pi.single (slots i) 1) =
      let Z := ExteriorAlgebra.map B₀ ((w.length.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ w.length (ℓ r) 0 (fun i => Pi.single (slots i) 1))
      ExteriorAlgebra.map S (Z-b.coord ∅ Z • b ∅) := by
    have hℓ : AnalyticAt ℂ (ℓ r) 0 := vacuumPlanarSpatial_logOrder_analyticAt E₀.toContinuousLinearMap ha (r+1)
    have h := G.iteratedFDeriv_comp_left
      (show ContDiffAt ℂ (w.length : ℕ∞ω) (ℓ r) 0 from hℓ.contDiffAt) (i := w.length) le_rfl
    rw [hF r]
    refine (congrArg ((w.length.factorial : ℂ)⁻¹ • ·)
      (DFunLike.congr_fun h (fun i => Pi.single (slots i) 1))).trans ?_
    change (w.length.factorial : ℂ)⁻¹ • G
      (iteratedFDeriv ℂ w.length (ℓ r) 0 (fun i => Pi.single (slots i) 1)) = _
    rw [← map_smul]
    exact (vacuumPlanarSpatial_outerPositive_eq_projectedPositive sites S _).symm
  simp_rw [hDeriv]
  rw [vacuumPlanarSpatial_rawPolynomial_restrict]
  cases w with
  | nil =>
    let e₀ : Fin 2 → CoefficientRgEdge := fun _ => (0,0)
    have hs := vacuumPlanarSpatial_outerEmpty_hasSum_polynomial_of_outputBounds Q K z heven L M e₀ sites
      W loc s hsite V g hV P p a c U hU hbound
    have hX₀ : X 0 = ∑ u ∈ vacuumPlanarWindowInputs W,
        vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e₀ 0) u := by
      unfold X
      apply Finset.sum_congr rfl
      intro u _
      unfold vacuumPlanarWindowInput
      congr 1
      simp only [physicalT3PlanarLabelledWindowAmplitude,vacuumPlanarWindowAmplitude,
        Pi.zero_apply,ite_self,Finset.sum_const_zero,Complex.exp_zero]
    have hcomp := vacuumPlanarSpatial_compensatingJet_polynomial P p V g
    have hj := vacuumPlanarSpatial_windowCompensator_bilinearForm P V ix
    have hquad : ∀ n (α : Fin n → JetLeg) (x : Fin n → Pt), n ≠ 2 → J.value n α x = 0 := by
      intro n α x hn
      dsimp only [J]
      rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
      simp [JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite, hn]
    have hJ := vacuumPlanarSpatial_rawPolynomial_eq_quadratic V cut ix J.value hcut₂ hquad
    have hK := vacuumPlanarSpatial_zeroJetPolynomial_eq_rawPolynomial V p ix cut k hcut
      (fun S hS => vacuumPlanarSpatial_ordinaryWindow_eq_zero_of_odd Q K L M sites z S W' hS)
    simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, true_and]
    change HasSum _ (vacuumPlanarSpatial_rawPolynomial V cut ix
      (sourceRGRawAdd (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel k p)) J.value))
    rw [vacuumPlanarSpatial_rawPolynomial_add, ← hK, hJ]
    simpa only [jw, hj, ℓ, hX₀, E₀, lift₀, LinearMap.id_comp] using hs
  | cons f fs =>
    let word := f :: fs
    let Jsrc := Finset.univ.image e
    let lbl (i : Fin q) : Jsrc := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let H (S : Finset FieldOccurrence) := vacuumPlanarTaylorMultiplicity (lbl ∘ slots) *
      mk S (coefficientRgSourceTupleMultiIndex (lbl ∘ slots))
    have hH : vacuumPlanarSpatial_zeroJetPolynomial V p g H =
        vacuumPlanarSpatial_rawPolynomial V cut ix
          (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel H p)) :=
      vacuumPlanarSpatial_zeroJetPolynomial_eq_rawPolynomial V p ix cut H hcut (fun S hS => by
        unfold H mk
        rw [vacuumPlanarSpatial_markedWindow_eq_zero_of_odd Q K L M sites z S W' hS, mul_zero])
    have hmem (u : CoefficientRgEdge) (hu : u ∈ word) : u ∈ Jsrc := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
      rw [← hslots i]
      exact (lbl (slots i)).property
    have he : (fun i => (⟨word.get i,hmem _ (List.get_mem _ _)⟩ : Jsrc)) = lbl ∘ slots :=
      funext (fun i => Subtype.ext (hslots i).symm)
    have hY : Y word = coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel H p) := by
      funext j α x
      change firstStepOrderedSourceEndpoint mk p (f,fs) j α x = _
      rw [firstStepOrderedSourceEndpoint_eq_readout_of_markedNorm mk p a c ρ hρ hw (f,fs) Jsrc hmem j α x, he]
      exact vacuumPlanarSpatial_markedReadout_eq_zeroJet mk a c ρ hρ hw p (lbl ∘ slots) j α x
    rw [hY, ← hH]
    simp only [List.cons_ne_nil, false_and, ite_false, add_zero]
    have hs := vacuumPlanarSpatial_outerMarked_hasSum_polynomial_of_doubleSummable
      Q K z L M sites W d V g p hV hR hsum (by simp : word.length ≠ 0) (lbl ∘ slots)
    refine hs.congr_fun (fun r => ?_)
    have hZ := allWord_outerLog_labelled_eq_markedOuterOrder Q K z heven L M e sites
      W (d := d) loc s hsite r slots
    simp only [ℓ, E₀, lift₀, LinearMap.id_comp] at hZ ⊢
    rw [hZ]

end TiltedIsing.Impl.RG.Packet3

