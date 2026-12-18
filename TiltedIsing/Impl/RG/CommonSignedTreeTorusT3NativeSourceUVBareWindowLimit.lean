-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPrincipalWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareWindowReadout
import Mathlib.Tactic

/-! # Convergence of the finite-window scalar on the original source positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology FirstSourceGaussianBanach

/-- The based scalar of the finite bare window, differentiated in the
labelled source directions, converges to the principal planar coefficient.
The limits use the original positions of all labels at each window. -/
theorem physicalT3_nativeUV_bareWindowTaylor_tendsto_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge) (ha' : 0 < a)
    (n : Finset HexVertex → ℕ) (site : (V : Finset HexVertex) → Fin (n V) → HexCoord)
    (loc : (V : Finset HexVertex) → HexVertex → Fin (n V))
    (hsite : ∀ V x, x ∈ V → site V (loc V x) = torusFirstStepModeCoordinates x.1) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C (V : Finset HexVertex) : Matrix (Fin (n V)) (Fin (n V)) ℂ :=
      fun i l => f (site V i - site V l)
    let Z V := allWordPlanarWindowPolynomial D β ξ K.weights (vacuumLiftedSourceEdge T e 0) V (loc V)
    let aug V t := gaussianCovarianceFunctional (C V) (Z V t)
    let I k := VacuumPositivePlanarCutoffHistory T e k
    let row (z : Σ k, I k) :=
      physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e z.2.1 z.2.2.1 z.2.2.2 j
    let original : Set (Σ k, I k) := {z | z.2.2.1.val.2 = 0}
    (∀ (V : Finset HexVertex) x, x ∈ V → firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    Summable (fun z => ‖row z‖) →
    (∀ V, aug V 0 ≠ 0) ∧
    Tendsto (fun V => ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
      (fun t => Complex.log (aug V t / aug V 0)) 0 (allWordCoordinateDirection (q+1)))
      atTop (𝓝 (∑' z : original, row z.val)) := by
  intro f act C Z aug I row original hRoot hMass
  have hRead (V : Finset HexVertex) :=
    allWord_bareVacuumWindow_readout_eq_rows_of_rootedActivity Q S O j K hK
      u W B hGram L M m a hm ha hdet hlocal hmass e ha' 0 V (site V) (loc V) (hsite V) (hRoot V)
  refine ⟨fun V => (hRead V).1, ?_⟩
  apply (physicalT3_nativeUV_principalPlanarOrders_tendsto_of_bareMass
    D β ξ K.weights S O e j hMass).congr'
  exact Eventually.of_forall fun V => (hRead V).2.symm

end TiltedIsing.Impl.RG.Packet3
