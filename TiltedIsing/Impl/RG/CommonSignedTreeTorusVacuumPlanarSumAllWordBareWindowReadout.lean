-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordDiscJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordScalarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonWindowAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import Mathlib.Tactic

/-! # Evaluation of the bare vacuum window on an arbitrary relative image -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance allWordBareWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordBareWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Normal convergence on the finite-source disc evaluates the original
bare history sum as the based logarithm on the same site window. -/
theorem allWord_bareVacuumWindow_readout_eq_rows_of_rootedActivity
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
    (γ : Fin q → rgPeriodLattice T.basis)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let Z := allWordPlanarWindowPolynomial D β ξ K.weights (vacuumLiftedSourceEdge T e γ) window loc
    let fits (k : ℕ) (i : VacuumPositivePlanarCutoffHistory T e k) :=
      i.2.1.val.2 = γ ∧ ∀ v, i.2.1.val.1 v ∈ vacuumPlanarWindowInputs window
    let row (k : ℕ) (i : VacuumPositivePlanarCutoffHistory T e k) :=
      physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e i.1 i.2.1 i.2.2 j
    (∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    gaussianCovarianceFunctional C (Z 0) ≠ 0 ∧
      ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
        (fun t => Complex.log (gaussianCovarianceFunctional C (Z t) / gaussianCovarianceFunctional C (Z 0)))
        0 (allWordCoordinateDirection (q+1)) =
      ∑' k : ℕ, ∑' i : {i : VacuumPositivePlanarCutoffHistory T e k // fits k i}, row k i.val := by
  classical
  intro f act C Z fits row hRoot
  let marks := vacuumLiftedSourceEdge T e γ
  let A := vacuumPlanarWindowInputs window
  let amp := physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks
  let X t := ∑ P ∈ A, vacuumPlanarWindowInput loc (amp t) P
  let F := (gaussianCovarianceFunctional C).toContinuousLinearMap
  let c (k : ℕ) t := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (X t)) (k+1)
  let v := allWordCoordinateDirection (q+1)
  have hX (t : Fin (q+1) → ℂ) : AnalyticAt ℂ X t :=
    allWord_outerInsertion_analyticAt D β ξ K.weights marks window loc t
  obtain ⟨R,M₀,hR,hM₀,hBound⟩ := allWord_windowOrderMajorant_of_rootedActivity
    Q S O j K hK u W B hGram L M m a hm ha hdet hlocal hmass marks ha' window site loc hsite hRoot
  have hc k : AnalyticOnNhd ℂ (c k) (Metric.ball 0 R) := fun t _ =>
    vacuumPlanarSpatial_logOrder_analyticAt F (hX t) (k+1)
  have hJ := allWordLabelledJet_norm_summable_of_disc 0 (q+1) v c R hR M₀ hM₀ hc
    (fun k t ht => hBound k t (by simpa [Metric.mem_ball, dist_zero_right] using ht))
  let N := (grassmannEvenPositiveSupports n).card+1
  have hN t : X t^N = 0 := vacuumPlanarSpatial_outerInsertion_pow_eq_zero window loc (amp t)
  have hF : F 1 = 1 := siteGaussian_one C
  have hLog := allWord_scalarActivity_basedLog_of_summable F hF q X (hX 0) N hN hJ
  refine ⟨hLog.1, ?_⟩
  have hsum := hLog.2.mul_left (((q+1).factorial : ℂ)⁻¹)
  refine hsum.tsum_eq.symm.trans (tsum_congr fun k => ?_)
  have hFull := allWordLabelledJet_top_eq_iteratedFDeriv 0 (q+1) v (c k)
    (hc k 0 (Metric.mem_ball_self hR))
  change ((q+1).factorial : ℂ)⁻¹ * AllWordLabelledJet.coeff (q+1) (fun _ => true)
    (allWordLabelledJet 0 (q+1) v (c k)) = _
  rw [hFull]
  have h := allWord_bareVacuumWindowOrder_eq_rows_of_site D β ξ K.weights S O e γ A site loc j
    (fun P hP x hx => hsite x ((mem_vacuumPlanarWindowInputs window P).mp hP hx)) k
  let E : {i : VacuumPositivePlanarCutoffHistory T e k // fits k i} ≃
      (Σ o : Fin (q+1) → Fin (k+1),
        {h : (Σ p : VacuumPlanarTuple T e o, VacuumBarePlanarHistory p.val.1) //
          h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A}) :=
    ⟨fun i => ⟨i.val.1,i.val.2,i.property⟩, fun i => ⟨⟨i.1,i.2.val⟩,i.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← E.symm.tsum_eq (fun i => row k i.val)]
  exact h

end TiltedIsing.Impl.RG.Packet3

