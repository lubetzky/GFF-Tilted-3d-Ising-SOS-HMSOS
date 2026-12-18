-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBasedReadout
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Removing the common mesh in the complete finite-window readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance vacuumPlanarReadoutWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarReadoutWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Two labelled source amplitudes are inserted at the original edges.
An interacting endpoint has the usual exponential factor. A free
endpoint has the exponential minus one, so it vanishes at zero source. -/
@[expose] noncomputable def vacuumPlanarWindowAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (A : Fin 2 → ℂ) (P : TorusFirstTreesPlanarInput) : ℂ :=
  let b := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  b * (if P.isRight then Complex.exp x - 1 else Complex.exp x)

/-- The very same sourced site polynomial is used at either cutoff. -/
@[expose] noncomputable def vacuumPlanarWindowPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (A : Fin 2 → ℂ) : Algebra n :=
  NormedSpace.exp (∑ P ∈ vacuumPlanarWindowInputs window,
    vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e A) P)

/-- At zero source the polynomial has exactly the insertion controlled
by the unmarked rooted window estimate. -/
theorem vacuumPlanarWindowPolynomial_zero
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) :
    vacuumPlanarWindowPolynomial D β ξ w e window loc 0 =
      NormedSpace.exp (∑ P ∈ vacuumPlanarWindowInputs window,
        vacuumPlanarWindowInput loc (fun Q => vacuumPlanarAllocatedAmplitude D β ξ w Q []) P) := by
  unfold vacuumPlanarWindowPolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  unfold vacuumPlanarWindowInput
  congr 1
  unfold vacuumPlanarWindowAmplitude vacuumPlanarAllocatedAmplitude
  classical
  simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, Complex.exp_zero, sub_self,
    List.map_nil, List.prod_nil, mul_one, and_true]
  cases P <;> simp

/-- The common polynomial is analytic even when the marks coincide. -/
theorem vacuumPlanarWindowPolynomial_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (A : Fin 2 → ℂ) :
    AnalyticAt ℂ (vacuumPlanarWindowPolynomial D β ξ w e window loc) A := by
  letI vacuumPlanarComplexNormedSpace : NormedSpace ℂ ℂ := NormedField.toNormedSpace
  let V := fun Y => ∑ P ∈ vacuumPlanarWindowInputs window,
    vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e Y) P
  have hV : AnalyticAt ℂ V A := by
    apply Finset.analyticAt_fun_sum
    intro P _
    let x (Y : Fin 2 → ℂ) := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then Y i else 0
    have hx : AnalyticAt ℂ x A := by
      apply Finset.analyticAt_fun_sum
      intro i _
      split
      · exact (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt A
      · exact analyticAt_const
    let b := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
      ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
    have hc : AnalyticAt ℂ
        (fun Y => if P.isRight then Complex.exp (x Y) - 1 else Complex.exp (x Y)) A := by
      by_cases hP : P.isRight = true
      · exact (hx.cexp'.sub (analyticAt_const (v := (1 : ℂ)))).congr
          (Eventually.of_forall (fun Y => (ite_eq_left hP).symm))
      · exact hx.cexp'.congr (Eventually.of_forall (fun Y => (ite_eq_right hP).symm))
    let M : ℂ →L[ℂ] ℂ := (LinearMap.id.smulRight b).toContinuousLinearMap
    have ha : AnalyticAt ℂ (fun Y => vacuumPlanarWindowAmplitude D β ξ w e Y P) A := by
      refine ((M.analyticAt _).comp hc).congr (Eventually.of_forall fun Y => ?_)
      unfold vacuumPlanarWindowAmplitude
      change (_ : ℂ) * b = b * _
      exact mul_comm _ _
    unfold vacuumPlanarWindowInput
    let B : Algebra n := ((vacuumBarePlanarWords (fun _ : Fin 1 => P) 0).map fun x =>
      ExteriorAlgebra.ι ℂ (if x.2 then whiteVector (loc x) else blackVector (loc x))).prod
    let L : ℂ →L[ℂ] Algebra n := (LinearMap.id.smulRight B).toContinuousLinearMap
    exact (L.analyticAt _).comp ha
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (V A)).comp hV

/-- All original endpoint words have even length, so the same window
polynomial belongs to the even algebra used in the finite cutoff identity. -/
theorem vacuumPlanarWindowPolynomial_even
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (A : Fin 2 → ℂ) :
    GrassmannEven (vacuumPlanarWindowPolynomial D β ξ w e window loc A) := by
  let V := ∑ P ∈ vacuumPlanarWindowInputs window,
    vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e A) P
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

private theorem vacuumPlanar_fderiv_moment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) {Z : X → Algebra n} {x : X}
    (hZ : AnalyticAt ℂ Z x) (b : X) :
    fderiv ℂ (fun z => gaussianCovarianceFunctional C (Z z)) x b =
      gaussianCovarianceFunctional C (fderiv ℂ Z x b) := by
  let L := (gaussianCovarianceFunctional C).toContinuousLinearMap
  have h := L.hasFDerivAt.comp x hZ.differentiableAt.hasFDerivAt
  exact congrArg (fun l : X →L[ℂ] ℂ => l b) h.fderiv

private theorem vacuumPlanar_mixedDerivative_moment
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) {Z : X → Algebra n} {x : X}
    (hZ : AnalyticAt ℂ Z x) (a b : X) :
    sourceDirectionalDerivative [a,b] (fun z => gaussianCovarianceFunctional C (Z z)) x =
      gaussianCovarianceFunctional C (iteratedFDeriv ℂ 2 Z x ![a,b]) := by
  letI vacuumPlanarMixedComplexSpace : NormedSpace ℂ ℂ := NormedField.toNormedSpace
  let L := (gaussianCovarianceFunctional C).toContinuousLinearMap
  let f := L ∘ Z
  have hf : AnalyticAt ℂ f x := (L.analyticAt _).comp hZ
  have hdiff := (hf.contDiffAt : ContDiffAt ℂ (2 : ℕ) f x).differentiableAt_iteratedFDeriv
    (m := 1) (by norm_num)
  have h : iteratedFDeriv ℂ 2 f x ![a,b] = sourceDirectionalDerivative [a,b] f x := by
    rw [hdiff.iteratedFDeriv_succ_apply_left' (m := ![a,b])]
    simp [sourceDirectionalDerivative, iteratedFDeriv_one_apply]
  change sourceDirectionalDerivative [a,b] f x = L (iteratedFDeriv ℂ 2 Z x ![a,b])
  have hcomp := L.iteratedFDeriv_comp_left (i := 2)
    (hZ.contDiffAt : ContDiffAt ℂ (2 : ℕ) Z x) le_rfl
  exact h.symm.trans (congrArg (fun m : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => X) ℂ =>
    m ![a,b]) hcomp)

/-- At a fixed window, the base, the two singly marked moments and the
two-mark moment all depend continuously on the covariance entries.
Thus the completed centered readout converges on the common mesh,
including the contact contribution when the two directions coincide. -/
theorem vacuumPlanarWindow_mixedReadout_tendsto_of_covariance
    {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (l : Filter I) (C : I → Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (G : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ j u v, Tendsto (fun i => C i j u v) l (𝓝 (G j u v)))
    (Z : X → Algebra n) (x a b : X) (hZ : AnalyticAt ℂ Z x)
    (hbase : ∀ j, gaussianCovarianceFunctional (G j) (Z x) ≠ 0) :
    let f (i : I) (j : Fin 2) (y : X) := gaussianCovarianceFunctional (C i j) (Z y)
    let g (j : Fin 2) (y : X) := gaussianCovarianceFunctional (G j) (Z y)
    let based (u : X → ℂ) := fun y => Complex.log (u y / u x)
    Tendsto (fun i => sourceDirectionalDerivative [a,b] (based (f i 1)) x -
      sourceDirectionalDerivative [a,b] (based (f i 0)) x) l
      (𝓝 (sourceDirectionalDerivative [a,b] (based (g 1)) x -
        sourceDirectionalDerivative [a,b] (based (g 0)) x)) := by
  intro f g based
  have hA (M : Matrix (Fin n) (Fin n) ℂ) :
      AnalyticAt ℂ (fun z => gaussianCovarianceFunctional M (Z z)) x :=
    ((gaussianCovarianceFunctional M).toContinuousLinearMap.analyticAt _).comp hZ
  have hread (j : Fin 2) :
      Tendsto (fun i => sourceDirectionalDerivative [a,b] (based (f i j)) x) l
        (𝓝 (sourceDirectionalDerivative [a,b] (based (g j)) x)) := by
    apply vacuumPlanar_basedLog_directional_two_tendsto_of_moments l (fun i => f i j) (g j) x a b
      (Eventually.of_forall fun i => hA (C i j)) (hA (G j)) (hbase j)
    · exact firstBulkGaussian_tendsto_of_covariance _ _ (hC j) (Z x)
    · simpa only [f, g, sourceDirectionalDerivative, vacuumPlanar_fderiv_moment _ hZ a] using
        firstBulkGaussian_tendsto_of_covariance (fun i => C i j) (G j) (hC j) (fderiv ℂ Z x a)
    · simpa only [f, g, sourceDirectionalDerivative, vacuumPlanar_fderiv_moment _ hZ b] using
        firstBulkGaussian_tendsto_of_covariance (fun i => C i j) (G j) (hC j) (fderiv ℂ Z x b)
    · simpa only [f, g, vacuumPlanar_mixedDerivative_moment _ hZ a b] using
        firstBulkGaussian_tendsto_of_covariance (fun i => C i j) (G j) (hC j)
          (iteratedFDeriv ℂ 2 Z x ![a,b])
  exact (hread 1).sub (hread 0)

/-- On the physical planar section, the two based logs of the single
finite polynomial have their mixed readout limit as the mesh tends
to zero. The site window and the two source edges are fixed here. -/
theorem physicalVacuumPlanarSection_mixedReadout_tendsto_of_pairingLimit
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R : ℝ)
    (hrow : ∀ j x, Tendsto (fun h => physicalVacuumPlanarSectionRow F z O R h j x) (𝓝[>] 0)
      (𝓝 (physicalVacuumNativeLatticeRow F z O j x))) :
    let C (h : ℝ) (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      physicalVacuumPlanarSectionRow F z O R h j (site u - site v)
    let G (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      physicalVacuumNativeLatticeRow F z O j (site u - site v)
    let Z := vacuumPlanarWindowPolynomial D β ξ w e window loc
    let f h j (A : Fin 2 → ℂ) := gaussianCovarianceFunctional (C h j) (Z A)
    let g j (A : Fin 2 → ℂ) := gaussianCovarianceFunctional (G j) (Z A)
    let based (u : (Fin 2 → ℂ) → ℂ) := fun A => Complex.log (u A / u 0)
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    (∀ j, gaussianCovarianceFunctional (G j) (NormedSpace.exp
      (∑ P ∈ vacuumPlanarWindowInputs window, vacuumPlanarWindowInput loc
        (fun P => vacuumPlanarAllocatedAmplitude D β ξ w P []) P)) ≠ 0) →
    (∀ᶠ h in 𝓝[>] 0, ∀ j, f h j 0 ≠ 0) ∧
    Tendsto (fun h => sourceDirectionalDerivative [v 0,v 1] (based (f h 1)) 0 -
      sourceDirectionalDerivative [v 0,v 1] (based (f h 0)) 0) (𝓝[>] 0)
      (𝓝 (sourceDirectionalDerivative [v 0,v 1] (based (g 1)) 0 -
        sourceDirectionalDerivative [v 0,v 1] (based (g 0)) 0)) := by
  classical
  intro C G Z f g based v hbase
  have hn : ∀ j, g j 0 ≠ 0 := by
    intro j
    change gaussianCovarianceFunctional (G j) (Z 0) ≠ 0
    rw [show Z 0 = _ from vacuumPlanarWindowPolynomial_zero D β ξ w e window loc]
    exact hbase j
  refine ⟨vacuumPlanarSection_base_ne_zero_eventually_of_limit F z O R site (Z 0) hrow hn, ?_⟩
  exact vacuumPlanarWindow_mixedReadout_tendsto_of_covariance (𝓝[>] 0) C G
    (fun j u v => hrow j (site u - site v)) Z 0 (v 0) (v 1)
    (vacuumPlanarWindowPolynomial_analyticAt D β ξ w e window loc 0) hn

end TiltedIsing.Impl.RG.Packet3

