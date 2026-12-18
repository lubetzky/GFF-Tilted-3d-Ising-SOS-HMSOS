-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialBaseMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSourceImages
import Mathlib.Tactic

/-! # The finite normalized spatial window converges at every relative source image -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

/-- The correction and shell sections of the actual native covariance. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeSectionMatrix
    (O : AdaptedInfraredCutoffData) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) : Matrix (Fin m) (Fin m) ℂ :=
  fun i k => (sourceRGShellPairing (movingNativeChart O)
    (adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0)).value
    ((ix i).1,(ix i).2.val) ((ix k).1,(ix k).2.val)

/-- At the larger cutoff the section matrix includes the literal first
native shell on the same occurrence enumeration. -/
theorem vacuumPlanarSpatial_sectionCutoffMatrix_one
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix =
      vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix + vacuumPlanarSpatial_nativeSectionMatrix O V ix := by
  ext i k
  have h := vacuumPlanarSpatial_sectionPairing_eq_correction_and_native P O hM 1
    ((ix i).1,(ix i).2.val) ((ix k).1,(ix k).2.val)
  simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
  exact h

/-- The same finite normalized polynomial has the physical mixed
readout in the spatial exhaustion. Its correction normalization is
eventually nonzero for all relative images simultaneously. -/
theorem vacuumPlanarSpatial_windowRatio_tendsto_of_memberReserves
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
    (T : RGTorusShape) (e : CoefficientRgEdge) (window : Finset HexVertex)
    {n : ℕ} (s : Fin n → Pt) (loc : HexVertex → Fin n)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V) :
    let P := sourceFastSetup F z
    let Γ := Fin 1 → rgPeriodLattice T.basis
    let Z (γ : Γ) := vacuumPlanarWindowPolynomial D β ξ K.weights
      (vacuumLiftedSourceEdge T (fun _ => e) γ) window loc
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
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    let read (R : Algebra n → ℂ) γ := (2 : ℂ)⁻¹ *
      sourceDirectionalDerivative [v 0,v 1] (fun t => Complex.log (R (Z γ t) / R (Z γ 0))) 0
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
    have he : Z γ 0 = Z γ₀ 0 :=
      vacuumPlanarSpatial_windowPolynomial_zero_sources D β ξ K.weights _ _ window loc
    rw [he]
    exact hV
  · intro γ
    let marks := vacuumLiftedSourceEdge T (fun _ => e) γ
    have hZ := vacuumPlanarWindowPolynomial_analyticAt D β ξ K.weights marks window loc 0
    have hZEven : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), GrassmannEven (Z γ t) := Eventually.of_forall
      (vacuumPlanarWindowPolynomial_even D β ξ K.weights marks window loc)
    have hL := vacuumPlanarSpatial_mixedReadout_tendsto_of_absorbedPairingLimit atTop
      0 (v 0) (v 1) m fast b w G H J (Z γ) hZ hZEven full
      (Eventually.of_forall hDet) hSite (hbase γ)
    simpa only [read, mul_sub] using hL.const_mul ((2 : ℂ)⁻¹)

end TiltedIsing.Impl.RG.Packet3

