-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordScalarActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylorList
import Mathlib.Tactic

/-! # The evaluated signed vacuum readout on the native finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance allWordNativeReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordNativeReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Each original native vacuum subword pays its own finite
activity coefficient. Summing the activities gives the physical based
logarithm on the whole labelled word, with the original Taylor factor. -/
theorem allWord_nativeVacuumSignedReadout_hasSum_of_subwordMass
    {n : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin n ≃ JetLeg × V)
    (m : ℕ) (U : SourceWord → Raw) (w labels : Fin (m+1) → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w)
    (hCut : ∀ u n (a : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → U u n a x = 0)
    (hMass : ∀ mask, let e := List.ofFn (allWordSubword (m+1) mask w)
      Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e i‖)) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let X (t : Fin (m+1) → ℂ) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (allWordRawGerm U w t)
    let Z t := gaussianCovarianceFunctional C (NormedSpace.exp (X t))
    Z 0 ≠ 0 ∧ HasSum (bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) (List.ofFn w))
      (((m+1).factorial : ℂ)⁻¹ *
        iteratedFDeriv ℂ (m+1) (fun t => Complex.log (Z t / Z 0)) 0 (allWordCoordinateDirection (m+1))) ∧
      Summable (fun r : ℕ => ‖allWordLabelledJet 0 (m+1) (allWordCoordinateDirection (m+1))
        (fun t => firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (X t)) (r+1))‖) := by
  intro C X Z
  let v := allWordCoordinateDirection (m+1)
  let d := allWordRawGermDirection labels
  let T := vacuumPlanarSpatialTaylorInput (allWordRawGerm U w) d 0
  let UV := vacuumPlanarSpatialRestrict V T
  let F := (gaussianCovarianceFunctional C).toContinuousLinearMap
  let c (r : ℕ) t := firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (X t)) r
  have hGerm := allWordRawGerm_analyticAt U w (0 : Fin (m+1) → ℂ)
  have hX : AnalyticAt ℂ X 0 := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix _ _ hGerm
  have hc (r : ℕ) : AnalyticAt ℂ (c r) 0 := vacuumPlanarSpatial_logOrder_analyticAt F hX r
  have hUV (u : SourceWord) (d₀ : ℕ) (a : Fin d₀ → JetLeg) (z : Fin d₀ → Pt)
      (h₀ : 2*cut < d₀) : UV u d₀ a z = 0 := by
    have hz (t : Fin (m+1) → ℂ) : allWordRawGerm U w t d₀ a z = 0 :=
      allWordRawGerm_eq_zero_of_coordinates U w d₀ a z (fun e => hCut e d₀ a z h₀) t
    unfold UV vacuumPlanarSpatialRestrict T vacuumPlanarSpatialTaylorInput
    have hD (dirs : List (Fin (m+1) → ℂ)) :
        sourceDirectionalDerivative dirs (fun _ : Fin (m+1) → ℂ => (0 : ℂ)) 0 = 0 := by
      cases dirs with
      | nil => rfl
      | cons v ds => exact congrFun (sourceDirectionalDerivative_const_of_ne_nil (v :: ds) (List.cons_ne_nil v ds) 0) 0
    simp only [funext hz,hD,mul_zero,ite_self]
  let A (r : ℕ) := allWordLabelledJet 0 (m+1) v (c (r+1))
  have hAxis : d ∘ labels = v := funext (allWordRawGermDirection_apply_label labels h)
  have hRow (mask : Fin (m+1) → Bool) :
      let k := allWordSubwordLength (m+1) mask
      let s := (k.factorial : ℂ)⁻¹
      let word := List.ofFn (allWordSubword (m+1) mask w)
      let row := bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) word
      Summable (fun r => ‖s * AllWordLabelledJet.coeff (m+1) mask (A r)‖) ∧
        HasSum (fun r => s * AllWordLabelledJet.coeff (m+1) mask (A r)) (∑' i, row i) := by
    intro k s word row
    let u := List.ofFn (allWordSubword (m+1) mask labels)
    have hMass' := allWord_nativeVacuumRows_summable_of_labelMap g V U w labels h f hf mask (hMass mask)
    have hs := vacuumPlanarSpatial_nativeActivity_hasSum_of_rowMass g V cut ix
      u (allWordRawGerm U w) 0 d hGerm hUV hMass'
    let L (r : ℕ) t := grassmannScalarPart n (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
        (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap) (X t)) (r+1))
    have hL (r : ℕ) : L r = c (r+1) := funext fun t =>
      vacuumPlanarSpatial_nativeLogCoeff_eq_scalarFunctional C (X t) (r+1)
    have hDir : d ∘ allWordSubword (m+1) mask labels = allWordSubword (m+1) mask v := by
      rw [← allWordSubword_comp,hAxis]
    have hA (r : ℕ) :
        (u.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ u.length (L r) 0 (d ∘ u.get) =
          s * AllWordLabelledJet.coeff (m+1) mask (A r) := by
      rw [hL r,show A r = allWordLabelledJet 0 (m+1) v (c (r+1)) from rfl,
        allWordLabelledJet_coeff_eq_iteratedFDeriv _ _ _ _ _ (hc _)]
      have he := allWord_iteratedTaylor_of_listOfFn (c (r+1)) 0 d
        (allWordSubword (m+1) mask labels)
      rw [hDir] at he
      exact he
    have he : u.map f = word := by
      unfold u word
      rw [List.map_ofFn,← allWordSubword_comp,hf]
    have hSum : (∑' i, bulkVacuumBBFRow g UV u i) = ∑' i, row i := by
      let E : BulkVacuumRowIndex u.length ≃ BulkVacuumRowIndex (u.map f).length :=
        Equiv.cast (congrArg BulkVacuumRowIndex (List.length_map (as := u) f).symm)
      calc
        _ = ∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) (u.map f) (E i) := by
          apply tsum_congr
          intro i
          exact allWord_nativeVacuumRow_eq_of_labelMap g V U w labels h f hf u
            (allWordSubword_sublist (m+1) labels mask) i
        _ = ∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) (u.map f) i := E.tsum_eq _
        _ = _ := congrArg (fun es => ∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) es i) he
    exact ⟨hs.1.congr (fun r => congrArg norm (hA r)),hSum ▸ hs.2.congr_fun (fun r => (hA r).symm)⟩
  have hAbs : Summable (fun r => ‖A r‖) := by
    apply allWordLabelledJet_norm_summable (m+1)
    intro mask
    let k := allWordSubwordLength (m+1) mask
    have hs := (hRow mask).1
    change Summable (fun r => ‖(k.factorial : ℂ)⁻¹ * AllWordLabelledJet.coeff (m+1) mask (A r)‖) at hs
    have h' := hs.mul_left ‖(k.factorial : ℂ)‖
    have hn : ‖(k.factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero _)
    simpa only [norm_mul,norm_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul] using h'
  let N := (grassmannEvenPositiveSupports n).card+1
  have hN (t : Fin (m+1) → ℂ) : X t^N = 0 :=
    vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (allWordRawGerm U w t)
  have hF : F 1 = 1 := siteGaussian_one C
  have hLog := allWord_scalarActivity_basedLog_of_summable F hF m X hX N hN hAbs
  have hAll := allWordSubword_all (m+1) w
  have hLen := congrArg List.length hAll
  simp only [List.length_ofFn] at hLen
  have ht := (hRow (fun _ => true)).2
  change HasSum (fun r => ((allWordSubwordLength (m+1) (fun _ => true)).factorial : ℂ)⁻¹ *
    AllWordLabelledJet.coeff (m+1) (fun _ => true) (A r))
    (∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U)
      (List.ofFn (allWordSubword (m+1) (fun _ => true) w)) i) at ht
  have hSumEq := congrArg (fun es => ∑' i, bulkVacuumBBFRow g
    (vacuumPlanarSpatialRestrict V U) es i) hAll
  have htt := ht.congr_fun (fun r => congrArg (fun d : ℕ => (d.factorial : ℂ)⁻¹ *
    AllWordLabelledJet.coeff (m+1) (fun _ => true) (A r)) hLen.symm)
  have hSum := hLog.2.mul_left (((m+1).factorial : ℂ)⁻¹)
  refine ⟨hLog.1,?_,hAbs⟩
  have hm := hMass (fun _ => true)
  change Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U)
    (List.ofFn (allWordSubword (m+1) (fun _ => true) w)) i‖) at hm
  rw [hAll] at hm
  exact hm.of_norm.hasSum_iff.mpr (hSumEq.symm.trans (htt.unique hSum))

end TiltedIsing.Impl.RG.Packet3

