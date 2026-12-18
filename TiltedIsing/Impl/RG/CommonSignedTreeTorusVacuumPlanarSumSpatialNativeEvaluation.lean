-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityReadout
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import Mathlib.Tactic

/-! # Evaluate the native activity at one under the absolute row mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarNativeEvaluationRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarNativeEvaluationSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The actual ordered spatial polynomial is analytic whenever its
finitely many input kernel coordinates are analytic. -/
theorem vacuumPlanarSpatial_rawPolynomial_analyticAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (f : A → Raw) (x₀ : A) (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    AnalyticAt ℂ (fun t => vacuumPlanarSpatial_rawPolynomial V cut ix (f t)) x₀ := by
  unfold vacuumPlanarSpatial_rawPolynomial
  apply Finset.univ.analyticAt_fun_sum
  intro y _
  let z := ((List.ofFn y.2).map (fun x => ExteriorAlgebra.ι ℂ
    (vacuumPlanarSpatial_jetGenerator ix x))).prod
  let L : ℂ →L[ℂ] Algebra m := (LinearMap.id.smulRight z).toContinuousLinearMap
  let term (t : A) := ((y.1.val.factorial : ℕ) : ℂ)⁻¹ •
    f t y.1.val (fun i => (y.2 i).1) (fun i => (y.2 i).2.val)
  change AnalyticAt ℂ (L ∘ term) x₀
  exact (L.analyticAt _).comp ((hf _ _ _).const_smul (c := ((y.1.val.factorial : ℕ) : ℂ)⁻¹))

/-- At a finite native section, the individual restricted rows sum to
the mixed readout of the based logarithm of the actual native moment.
The four source coefficients are bounded by their own absolute row mass.
The factorial exponential evaluates the native activity at one. -/
theorem vacuumPlanarSpatial_nativeVacuum_hasSum_of_rowMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (e b : CoefficientRgEdge) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀)
    (N : ℕ) (hN : ∀ t, (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))^N = 0) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let E := gaussianCovarianceFunctional C
    let X (t : A) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)
    let Z (t : A) := E (NormedSpace.exp (X t))
    let UV := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀)
    (∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut → UV w n a x = 0) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [b] i‖) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV [e,b] i‖) →
    Z x₀ ≠ 0 ∧ HasSum (bulkVacuumBBFRow g UV [e,b]) ((2 : ℂ)⁻¹ *
      sourceDirectionalDerivative [direction e,direction b] (fun t => Complex.log (Z t / Z x₀)) x₀) := by
  intro C E X Z UV hCut habs₀ habs₁ habs₂ habs₁₂
  let a := direction e
  let q := direction b
  let F := E.toContinuousLinearMap
  let c (n : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries E (X t)) n
  have hX := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f x₀ hf
  have hfE : F.toLinearMap = E := rfl
  have hc (n : ℕ) : AnalyticAt ℂ (c n) x₀ := by
    have h := vacuumPlanarSpatial_logOrder_analyticAt F hX n
    rwa [hfE] at h
  have hRow (w : SourceWord) (hAbs : Summable (fun i => ‖bulkVacuumBBFRow g UV w i‖)) :
      let R (r : ℕ) := (w.length.factorial : ℂ)⁻¹ *
        sourceDirectionalDerivative (w.map direction) (c (r+1)) x₀
      Summable (fun r => ‖R r‖) ∧ HasSum R (∑' i, bulkVacuumBBFRow g UV w i) := by
    intro R
    have h := vacuumPlanarSpatial_nativeActivity_hasSum_of_rowMass g V cut ix w f x₀ direction hf hCut hAbs
    have hEq (r : ℕ) : R r = (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (c (r+1)) x₀ (direction ∘ w.get) := by
      unfold R
      rw [← List.ofFn_getElem_eq_map w direction, sourceDirectionalDerivative_ofFn (hc _)]
      exact congrArg (fun v : Fin w.length → A => (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length (c (r+1)) x₀ v)
        (funext (fun j => congrArg direction (List.get_eq_getElem (l := w) (i := j)).symm))
    let L (r : ℕ) (t : A) := grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap) (X t)) (r+1))
    let G (r : ℕ) := (w.length.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ w.length (L r) x₀ (direction ∘ w.get)
    have hG (r : ℕ) : G r = R r := by
      have hL : L r = c (r+1) :=
        funext (fun t => vacuumPlanarSpatial_nativeLogCoeff_eq_scalarFunctional C (X t) (r+1))
      exact (congrArg (fun l : A → ℂ => (w.length.factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ w.length l x₀ (direction ∘ w.get)) hL).trans (hEq r).symm
    exact ⟨h.1.congr (fun r => congrArg norm (hG r)), h.2.congr_fun (fun r => (hG r).symm)⟩
  let J (n : ℕ) := vacuumPlanarSpatial_labelledJet (c n) x₀ a q
  have h₀ : Summable (fun n : ℕ => ‖(J (n+1)).fst.fst‖) := by
    change Summable (fun n : ℕ => ‖c (n+1) x₀‖)
    simpa only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, List.map_nil,
      sourceDirectionalDerivative] using (hRow [] habs₀).1
  have h₁ : Summable (fun n : ℕ => ‖(J (n+1)).snd.fst‖) := by
    change Summable (fun n : ℕ => ‖fderiv ℂ (c (n+1)) x₀ a‖)
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, List.map_cons, List.map_nil, sourceDirectionalDerivative] using (hRow [e] habs₁).1
  have h₂ : Summable (fun n : ℕ => ‖(J (n+1)).fst.snd‖) := by
    change Summable (fun n : ℕ => ‖fderiv ℂ (c (n+1)) x₀ q‖)
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, List.map_cons, List.map_nil, sourceDirectionalDerivative] using (hRow [b] habs₂).1
  have hMixed (n : ℕ) : (2 : ℂ)⁻¹ * (J (n+1)).snd.snd = ([e,b].length.factorial : ℂ)⁻¹ *
      sourceDirectionalDerivative ([e,b].map direction) (c (n+1)) x₀ := by
    change (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,q] (c (n+1)) x₀ = _
    norm_num [a, q]
  have h₁₂ : Summable (fun n : ℕ => ‖(J (n+1)).snd.snd‖) := by
    have h := ((hRow [e,b] habs₁₂).1.mul_left 2)
    refine h.congr (fun n => ?_)
    simp only [← hMixed n, norm_mul, norm_inv, Complex.norm_ofNat]
    ring
  have hJ := vacuumPlanarSpatial_labelledJet_norm_summable (fun n : ℕ => J (n+1)) h₀ h₂ h₁ h₁₂
  have hF : F 1 = 1 := siteGaussian_one C
  obtain ⟨hZ, hsum⟩ := vacuumPlanarSpatial_scalarActivity_basedLog_of_summable F hF X x₀ a q hX N hN hJ
  have hSum := hsum.congr_fun (fun n => (hMixed n).symm)
  exact ⟨hZ, habs₁₂.of_norm.hasSum_iff.mpr ((hRow [e,b] habs₁₂).2.unique hSum)⟩

end TiltedIsing.Impl.RG.Packet3

