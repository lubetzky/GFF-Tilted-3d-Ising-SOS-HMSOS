-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionDictionary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordPointwiseRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOuterInput
import Mathlib.Tactic

/-! # The positive correction of the compensated outer window at every source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ENNReal FirstSourceGaussianBanach

/-- On the actual outer window, the selected positive correction orders
sum to the exterior realization of the restricted `orderedField`.
The statement holds for all labelled subwords of
any length, including the empty word and coincident marked edges. -/
theorem allWord_correctionWindow_hasSum_of_rootEnvelope
    [LinearOrder FieldOccurrence] {m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (gc : JetKernelOneStepPairingData p) (V : Finset Pt)
    (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (E : Finset CoefficientRgEdge)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hMarked : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    {κ s Ci Cg Cp ρ₁ : ℝ} (G₀ : SourceMergerRowBounds (sourceRGRescaledPairing gc s) κ s Ci Cg Cp)
    (hρ₁ : 0 < ρ₁) (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ₁ s))
    (w : SourceWord) (hE : ∀ u ∈ w, u ∈ E)
    (hMass : ∀ k a (x : Fin (k+2) → V),
      Summable (vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a (Subtype.val ∘ x))) :
    let U := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    let f := vacuumPlanarSpatial_outerWindowGerm ordinary marked J E
    let direction := vacuumPlanarSpatial_outerWindowDirection E
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      gc.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let G := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let F (r : ℕ) (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries G (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)))
        (r+1))
    (∀ u n α x, ‖U u n α x‖ ≤ ‖B u n α x‖) →
    HasSum (fun r => (w.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ w.length (F r) 0 (direction ∘ w.get))
        (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
          (vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U)) w)) := by
  classical
  intro U f direction C G F hU
  let R := vacuumPlanarSpatialTaylorInput f direction 0
  let K := vacuumPlanarSpatialRestrict V R
  let K₀ := vacuumPlanarSpatialRestrict V U
  have hR (u : SourceWord) : R u = if ∀ v ∈ u, v ∈ E then U u else 0 :=
    vacuumPlanarSpatial_outerWindowGerm_taylor ordinary marked J E a c ρ hρ hMarked u
  have hf (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      AnalyticAt ℂ (fun t => f t n α x) 0 :=
    vacuumPlanarSpatial_outerWindowGerm_analyticAt ordinary marked J E a c ρ hρ hMarked n α x
  have hRbound (u : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖R u n α x‖ ≤ ‖B u n α x‖ := by
    rw [hR u]
    split_ifs
    · exact hU u n α x
    · simpa only [Pi.zero_apply, norm_zero] using norm_nonneg (B u n α x)
  have hRestrict (u : SourceWord) (hu : ∀ v ∈ u, v ∈ E) : K u = K₀ u := by
    funext n α x
    unfold K K₀ vacuumPlanarSpatialRestrict
    rw [hR u, ite_eq_left hu]
  have hK (u : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
      (hn : 2*cut < n) : K u n α x = 0 := by
    by_cases hu : ∀ v ∈ u, v ∈ E
    · rw [hRestrict u hu]
      exact vacuumPlanarSpatial_restrictedOuter_eq_zero_of_card_lt
        ordinary marked a c ρ hρ hMarked J V u n (lt_of_le_of_lt hcut hn) α x
    · unfold K vacuumPlanarSpatialRestrict
      simp only [hR u, ite_eq_right hu, Pi.zero_apply, ite_self]
  have hAlt (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      jetKernelOneStepAlternating (K w n) α x = K w n α x := by
    rw [hRestrict w hE]
    exact vacuumPlanarSpatial_correctionCarry_outerInput
      ordinary marked a c ρ hρ hMarked J V w n α x
  have hKbound (u : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖K u n a x‖ ≤ ‖B u n a x‖ := by
    unfold K vacuumPlanarSpatialRestrict
    split
    · exact hRbound u n a x
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  have hRoots (k : ℕ) (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → V) :=
    (allWord_correctionRoots_hasSum_of_relativeMass G₀ hρ₁ B K hB hSector hKbound
      w k a (Subtype.val ∘ x) (hMass k a x)).1
  have hS := allWord_correctionDictionary_hasSum_of_rootMass gc V cut ix hcut
      w f 0 direction hf hK hAlt hRoots
  have hW : orderedField gc K w = orderedField gc K₀ w :=
    vacuumPlanarSpatial_orderedField_congr_on_sourceWindow gc K K₀ E w hE hRestrict
  have hOut : vacuumPlanarSpatialRestrict V (orderedField gc K) w =
      vacuumPlanarSpatialRestrict V (orderedField gc K₀) w := by
    funext n α x
    unfold vacuumPlanarSpatialRestrict
    rw [hW]
  exact (congrArg (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix) hOut) ▸ hS

end TiltedIsing.Impl.RG.Packet3

