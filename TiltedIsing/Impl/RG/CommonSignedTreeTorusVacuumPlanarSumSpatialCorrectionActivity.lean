-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionWindowDictionary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawTaylor
import Mathlib.Tactic

/-! # The compensated correction in the two labelled source slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarCorrectionActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarCorrectionActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The ordered mixed derivative appearing in the two labelled slots
is the corresponding value of the iterated Fréchet derivative. -/
theorem vacuumPlanarSpatial_labelledJet_iteratedFDeriv_two
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (f : A → B) (x : A) (ab : Fin 2 → A) (hf : AnalyticAt ℂ f x) :
    (vacuumPlanarSpatial_labelledJet f x (ab 0) (ab 1)).snd.snd = iteratedFDeriv ℂ 2 f x ab := by
  let L := ContinuousLinearMap.apply ℂ B (ab 1)
  have h := (L.hasFDerivAt.comp x hf.fderiv.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (L ∘ fderiv ℂ f) x (ab 0) = _
  rw [h, iteratedFDeriv_two_apply]
  rfl

/-- The compensated correction activity has one genuine sum in the
two-source algebra. Its four coordinates come from the original carry,
proper unary contractions, and branching at their specified orders. -/
theorem vacuumPlanarSpatial_correctionWindowActivity_hasSum_of_selectedMass
    [LinearOrder FieldOccurrence] {m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (gc g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (E : Finset CoefficientRgEdge)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hMarked : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (B : SourceWord → Raw) (T : RGTorusShape) (e b : E)
    (hMass : VacuumPlanarExpandedActivityMass gc g B T e.val) :
    let U := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    let f := vacuumPlanarSpatial_outerWindowGerm ordinary marked J E
    let direction := vacuumPlanarSpatial_outerWindowDirection E
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      gc.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let G := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let F (r : ℕ) (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries G (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))) (r+1))
    let U' := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    let H (w : SourceWord) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (U' w)
    (∀ u n α x, ‖U u n α x‖ ≤ ‖B u n α x‖) →
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (F r) 0 (direction e.val) (direction b.val))
      ⟨⟨H [],H [b.val]⟩,⟨H [e.val],(2 : ℂ) • H [e.val,b.val]⟩⟩ := by
  intro U f direction C G F U' H hU
  let a₀ := direction e.val
  let a₁ := direction b.val
  let JF (r : ℕ) := vacuumPlanarSpatial_labelledJet (F r) 0 a₀ a₁
  have hs (w : SourceWord) (hw : w.length ≤ 2) (hE : ∀ u ∈ w, u ∈ E) :
      HasSum (fun r => (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length (F r) 0 (direction ∘ w.get))
        (H w) :=
    vacuumPlanarSpatial_correctionWindowTwoJet_hasSum_of_selectedMass gc g V cut ix hcut
      ordinary marked J E a c ρ hρ hMarked B T e.val hMass w hw hE hU
  have h₀ : HasSum (fun n => (JF n).fst.fst) (H []) := by
    change HasSum (fun n => F n 0) _
    simpa only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply] using hs [] (by decide) (by simp)
  have h₁ : HasSum (fun n => (JF n).snd.fst) (H [e.val]) := by
    change HasSum (fun n => fderiv ℂ (F n) 0 a₀) _
    have h := hs [e.val] (by simp) (by simp)
    refine h.congr_fun (fun n => ?_)
    have hd := iteratedFDeriv_one_apply (𝕜 := ℂ) (f := F n) (x := 0) (direction ∘ [e.val].get)
    rw [show (([e.val].length.factorial : ℕ) : ℂ) = 1 by norm_num, inv_one, one_smul]
    exact hd.symm
  have h₂ : HasSum (fun n => (JF n).fst.snd) (H [b.val]) := by
    change HasSum (fun n => fderiv ℂ (F n) 0 a₁) _
    have h := hs [b.val] (by simp) (by simp)
    refine h.congr_fun (fun n => ?_)
    have hd := iteratedFDeriv_one_apply (𝕜 := ℂ) (f := F n) (x := 0) (direction ∘ [b.val].get)
    rw [show (([b.val].length.factorial : ℕ) : ℂ) = 1 by norm_num, inv_one, one_smul]
    exact hd.symm
  have hf (r : ℕ) : AnalyticAt ℂ (F r) 0 := by
    let Q : Algebra m →L[ℂ] Algebra m := (vacuumPlanarSpatial_positivePart m).toContinuousLinearMap
    have hX := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f 0
      (vacuumPlanarSpatial_outerWindowGerm_analyticAt ordinary marked J E a c ρ hρ hMarked)
    exact (Q.analyticAt _).comp (vacuumPlanarSpatial_logOrder_analyticAt G.toContinuousLinearMap hX (r+1))
  have hLast : HasSum (fun n => (JF n).snd.snd) ((2 : ℂ) • H [e.val,b.val]) := by
    have hbase := hs [e.val,b.val] (by simp) (by simp [e.property,b.property])
    have hh := hbase.const_smul (2 : ℂ)
    refine hh.congr_fun (fun n => ?_)
    have hd := vacuumPlanarSpatial_labelledJet_iteratedFDeriv_two (F n) 0
      (direction ∘ [e.val,b.val].get) (hf n)
    rw [smul_smul]
    change (JF n).snd.snd = ((2 : ℂ) * ((2 : ℂ)⁻¹)) •
      iteratedFDeriv ℂ 2 (F n) 0 (direction ∘ [e.val,b.val].get)
    rw [mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    exact hd
  exact vacuumPlanarSpatial_labelledJet_hasSum JF _ _ _ _ h₀ h₁ h₂ hLast

end TiltedIsing.Impl.RG.Packet3

