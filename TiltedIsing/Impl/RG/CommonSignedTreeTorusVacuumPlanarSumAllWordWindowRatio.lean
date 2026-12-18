-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowRatioLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowLogLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import Mathlib.Tactic

/-! # The normalized plane window at both cutoffs for every positive word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

/-- For each tuple of relative images, the normalized finite moment
converges to the difference of the two absorbed window readouts on the
same labelled word. The zero-activity denominator is common to the
image tuples and all labelled source directions. -/
theorem vacuumPlanarSpatial_allWordWindowRatio_tendsto_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart F z O)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hF : F.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O M)
    (T : RGTorusShape) (q : ℕ) (e : Fin (q+1) → CoefficientRgEdge) (window : Finset HexVertex)
    {n : ℕ} (s : Fin n → Pt) (loc : HexVertex → Fin n)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V) :
    let P := sourceFastSetup F z
    let Γ := Fin q → rgPeriodLattice T.basis
    let Z (γ : Γ) := allWordPlanarWindowPolynomial D β ξ K.weights
      (vacuumLiftedSourceEdge T e γ) window loc
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (V : Finset Pt) (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s i-x.val)
    let W (V : Finset Pt) (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (x.val-s i)
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0 (B V)
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1 (W V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let G V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let H V := vacuumPlanarSpatial_nativeSectionMatrix O V (ix V)
    let Y V X := finiteVolumeShellMoment (G V) LinearMap.id LinearMap.id
      (finiteVolumeShellMoment fast LinearMap.id
        (firstStepGaussianLinearGeneratorMap (b V) (w V)) X * bilinearExp (m V) (J V))
    let ratio V (X : Algebra n) := gaussianCovarianceFunctional (H V)
      (IsNilpotent.exp (finiteVolumeConnectedInteraction
        ((grassmannScalarPart (m V) (Y V X))⁻¹ • Y V X)))
    let full (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      physicalVacuumNativeLatticeRow F z O j (s u-s v)
    let f (j : Fin 2) (X : Algebra n) := gaussianCovarianceFunctional (full j) X
    let v := allWordCoordinateDirection (q+1)
    let read (R : Algebra n → ℂ) γ := ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (fun t => Complex.log (R (Z γ t) / R (Z γ 0))) 0 v
    (∀ γ j, f j (Z γ 0) ≠ 0) →
    (∀ᶠ V : Finset Pt in atTop, ∀ γ, grassmannScalarPart (m V) (Y V (Z γ 0)) ≠ 0) ∧
    ∀ γ, Tendsto (fun V : Finset Pt => read (ratio V) γ) atTop (𝓝 (read (f 1) γ - read (f 0) γ)) := by
  classical
  intro P Γ Z fast B W b w J G H Y ratio full f v read hbase
  let C' (V : Finset Pt) (j : Fin 2) := if j = 0 then G V else G V + H V
  let A V j := 1 + (J V).transpose * C' V j
  let K' V j := C' V j * (A V j)⁻¹
  let site V j := fast + Matrix.of (fun u v => ∑ i, ∑ k, b V u i * K' V j i k * w V v k)
  have hG V j : C' V j = vacuumPlanarSpatial_sectionCutoffMatrix O j V (ix V) := by
    fin_cases j
    · rfl
    · exact (vacuumPlanarSpatial_sectionCutoffMatrix_one P O hM V (ix V)).symm
  have h := vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves F z O hO K hF hscale
    hboundary hsep hprofile hfast M hM₀ hM s m ix
  have hDet : ∀ V j, (A V j).det ≠ 0 := by
    intro V j
    change (1 + (J V).transpose * C' V j).det ≠ 0
    rw [hG V j]
    exact h.1 V j
  have hSite (j : Fin 2) (u v : Fin n) :
      Tendsto (fun V : Finset Pt => site V j u v) atTop (𝓝 (full j u v)) := by
    refine (h.2 j u v).congr' (Eventually.of_forall fun V => ?_)
    let read (C : Matrix (Fin (m V)) (Fin (m V)) ℂ) :=
      (fast + Matrix.of (fun u v => ∑ i, ∑ k,
        b V u i * (C * (1 + (J V).transpose * C)⁻¹) i k * w V v k)) u v
    exact congrArg read (hG V j).symm
  constructor
  · let γ₀ : Γ := fun _ => 0
    have hN := vacuumPlanarSpatial_baseMoment_eventually_ne_zero atTop m fast b w G J
      (Z γ₀ 0) (full 0) (Eventually.of_forall fun V => hDet V 0) (hSite 0) (hbase γ₀ 0)
    filter_upwards [hN] with V hV γ
    have he : Z γ 0 = Z γ₀ 0 := by
      unfold Z allWordPlanarWindowPolynomial
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      unfold vacuumPlanarWindowInput
      congr 1
      simp only [physicalT3PlanarLabelledWindowAmplitude,Pi.zero_apply,ite_self,
        Finset.sum_const_zero,Complex.exp_zero]
    rw [he]
    exact hV
  · intro γ
    let marks := vacuumLiftedSourceEdge T e γ
    let X (t : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs window,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
    have hX : AnalyticAt ℂ X 0 := allWord_outerInsertion_analyticAt D β ξ K.weights marks window loc 0
    have hZ : AnalyticAt ℂ (Z γ) 0 :=
      (NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX
    have hZEven : ∀ᶠ t in 𝓝 (0 : Fin (q+1) → ℂ), GrassmannEven (Z γ t) := Eventually.of_forall
      (allWordPlanarWindowPolynomial_even D β ξ K.weights marks window loc)
    exact vacuumPlanarSpatial_wordReadout_tendsto_of_absorbedPairingLimit atTop
      0 q v m fast b w G H J (Z γ) hZ hZEven full
      (Eventually.of_forall hDet) hSite (hbase γ)

end TiltedIsing.Impl.RG.Packet3
