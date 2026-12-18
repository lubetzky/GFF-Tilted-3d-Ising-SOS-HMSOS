-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionActivity
import Mathlib.Tactic

/-! # The four absolute native scalar activity slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance fieldNativeScalarRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldNativeScalarSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The four scalar slots of the native activity are summable under the
individual native row masses. The two-mark slot restores its factor of
two when passing from the normalized Taylor coefficient to the mixed
derivative in the labelled source algebra. -/
theorem vacuumPlanarSpatial_nativeScalarJet_norm_summable_of_rowMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (e b : CoefficientRgEdge) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let L (r : ℕ) (t : A) := grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))) (r+1))
    let UV := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀)
    (∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut → UV w n a x = 0) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [b] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e,b] i‖) →
    Summable (fun r => ‖vacuumPlanarSpatial_labelledJet (L r) x₀ (direction e) (direction b)‖)
    := by
  intro C E L UV hCut hEmpty hLeft hRight hBoth
  let J (r : ℕ) := vacuumPlanarSpatial_labelledJet (L r) x₀ (direction e) (direction b)
  have hMass (w : SourceWord) (hAbs : Summable (fun i => ‖bulkVacuumBBFRow g UV w i‖)) :
      Summable (fun r => ‖(w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (L r) x₀ (direction ∘ w.get)‖) :=
    (vacuumPlanarSpatial_nativeActivity_hasSum_of_rowMass g V cut ix w f x₀ direction hf hCut hAbs).1
  have h₀ : Summable (fun r => ‖(J r).fst.fst‖) := by
    change Summable (fun r => ‖L r x₀‖)
    simpa only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedFDeriv_zero_apply] using hMass [] hEmpty
  have h₁ : Summable (fun r => ‖(J r).snd.fst‖) := by
    change Summable (fun r => ‖fderiv ℂ (L r) x₀ (direction e)‖)
    refine (hMass [e] hLeft).congr (fun r => ?_)
    have hd := iteratedFDeriv_one_apply (𝕜 := ℂ) (f := L r) (x := x₀)
      (direction ∘ [e].get)
    rw [show (([e].length.factorial : ℕ) : ℂ) = 1 by norm_num, inv_one, one_mul]
    exact congrArg norm hd
  have h₂ : Summable (fun r => ‖(J r).fst.snd‖) := by
    change Summable (fun r => ‖fderiv ℂ (L r) x₀ (direction b)‖)
    refine (hMass [b] hRight).congr (fun r => ?_)
    have hd := iteratedFDeriv_one_apply (𝕜 := ℂ) (f := L r) (x := x₀)
      (direction ∘ [b].get)
    rw [show (([b].length.factorial : ℕ) : ℂ) = 1 by norm_num, inv_one, one_mul]
    exact congrArg norm hd
  have hX := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f x₀ hf
  have hL (r : ℕ) : AnalyticAt ℂ (L r) x₀ :=
    ((grassmannScalarPart m).toContinuousLinearMap.analyticAt _).comp
      (vacuumPlanarSpatial_logOrder_analyticAt E.toContinuousLinearMap hX (r+1))
  have h₁₂ : Summable (fun r => ‖(J r).snd.snd‖) := by
    refine ((hMass [e,b] hBoth).mul_left 2).congr (fun r => ?_)
    have hMix := vacuumPlanarSpatial_labelledJet_iteratedFDeriv_two (L r) x₀
      (direction ∘ [e,b].get) (hL r)
    change (J r).snd.snd = _ at hMix
    change (2 : ℝ) * ‖(2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 (L r) x₀ (direction ∘ [e,b].get)‖ =
      ‖(J r).snd.snd‖
    rw [← hMix]
    simp only [norm_mul, norm_inv, Complex.norm_ofNat] <;> ring
  exact vacuumPlanarSpatial_labelledJet_norm_summable J h₀ h₂ h₁ h₁₂

end TiltedIsing.Impl.RG.Packet3

