-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionAbsorption
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorAbsorbed
import Mathlib.Tactic

/-! # Exhaust both absorbed cutoff site matrices through the physical exterior lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology Matrix

/-- The unabsorbed matrix on an enumerated complete jet section. -/
@[expose] noncomputable def vacuumPlanarSpatial_sectionCutoffMatrix
    (O : AdaptedInfraredCutoffData) (j : Fin 2) {m : ℕ}
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) : Matrix (Fin m) (Fin m) ℂ :=
  fun i k => (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j)).value
    ((ix i).1,(ix i).2.val) ((ix k).1,(ix k).2.val)

/-- In the actual projected spatial charts both full denominators are
nonzero and the induced site matrices converge to the two physical
absorbed plane covariances on the fixed site algebra. -/
theorem vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves
    {C : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hF : F.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O M)
    {n : ℕ} (s : Fin n → Pt) (m : Finset Pt → ℕ)
    (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V) :
    let P := sourceFastSetup F z
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => D.covariance.kernel z (s u - s v)
    let B (V : Finset Pt) (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ) * D.externalKernel z (s i-x.val)
    let W (V : Finset Pt) (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ)⁻¹ * D.externalKernel z (x.val-s i)
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0 (B V)
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1 (W V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let G V j := vacuumPlanarSpatial_sectionCutoffMatrix O j V (ix V)
    let A V j := 1 + (J V).transpose * G V j
    let K V j := G V j * (A V j)⁻¹
    let site V j := fast + Matrix.of (fun u v => ∑ i, ∑ k, b V u i * K V j i k * w V v k)
    (∀ V j, (A V j).det ≠ 0) ∧ ∀ j u v, Tendsto (fun V : Finset Pt => site V j u v) atTop
      (𝓝 (physicalVacuumNativeLatticeRow F z O j (s u-s v))) := by
  classical
  intro P fast B W b w J G A K site
  let red (j f : Fin 2) (x : Pt) := shellInverseFourierInterpolation
    (fun q => vacuumPlanarSectionDiagonal O j f q * vacuumPlanarSectionJet P f q) (rgIntegerDisplacement x)
  let c (j f : Fin 2) (x : Pt) := shellInverseFourierInterpolation
    (vacuumPlanarSectionDiagonal O j f) (rgIntegerDisplacement x)
  let R (j f : Fin 2) (V : Finset Pt) (x y : V) :=
    ((1 + Matrix.of (fun u v : V => red j f (u.val-v.val)))⁻¹ *ᵥ
      (fun u : V => c j f (u.val-y.val))) x
  have hSection (V : Finset Pt) (j : Fin 2) :
      (A V j).det ≠ 0 ∧ ∀ (x y : V × Fin 2),
        K V j ((ix V).symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1))
          ((ix V).symm ((jetWhiteLabel y.2,JetMultiIndex.zero),y.1)) =
            if x.2 = y.2 then R j y.2 V x.1 y.1 else 0 :=
    vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM j
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM j) V (ix V)
  refine ⟨fun V j => (hSection V j).1, fun j u v => ?_⟩
  have hFourier (f : Fin 2) :=
    vacuumPlanarSpatial_selectedReducedLine_tendsto P O hM₀ hM j f
  have hBound (f : Fin 2) (V : Finset Pt) (x y : V) : ‖R j f V x y‖ ≤ 2*M :=
    (((hM j f).2.2.2.2.2.2 V).2 x y)
  have hv (f : Fin 2) (x : Pt) :
      ‖shellInverseFourierInterpolation (physicalTorusUVLocalCorrection P O j f)
        (rgIntegerDisplacement x)‖ ≤ 2*M :=
    ((hM j f).2.2.2.2.2.1 x).trans (by linarith)
  have hlim := vacuumPlanarSpatial_movingAbsorbedExterior_tendsto_of_chart F z O hO D
    hF hscale hboundary hsep hprofile j (R j) (2*M) (by positivity) hBound
    (fun f => (hFourier f).1) (fun f => (hM j f).2.1) hv (fun f => (hFourier f).2) (s u) (s v)
  refine hlim.congr' (Eventually.of_forall fun V => ?_)
  have hPair (f f' : Fin 2) (x y : V) :
      K V j ((ix V).symm ((jetBlackLabel f,JetMultiIndex.zero),x))
        ((ix V).symm ((jetWhiteLabel f',JetMultiIndex.zero),y)) =
        if f = f' then R j f V x y else 0 := by
    have h := (hSection V j).2 (x,f) (y,f')
    by_cases hf : f = f'
    · subst f'
      simpa only [ite_true] using h
    · simpa only [ite_eq_right hf] using h
  have hEq := vacuumPlanarSpatial_sectionLift_covariance_physical D z V (ix V) O.shell.p s
    (K V j) (fun f => R j f V) hPair u v
  change _ = fast u v + (∑ i, ∑ k, b V u i * K V j i k * w V v k)
  exact congrArg₂ (· + ·) (hfast (s u-s v)).symm hEq.symm

end TiltedIsing.Impl.RG.Packet3

