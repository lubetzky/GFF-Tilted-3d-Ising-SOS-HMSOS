-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDictionary
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDictionary
import Mathlib.Tactic

/-! # Signed and absolute correction activities of an arbitrary labelled word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarAllWordCorrectionRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance vacuumPlanarAllWordCorrectionSMul (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

/-- The labelled positive-degree coefficients of the actual correction
logarithm sum to the exterior polynomial of the spatially restricted
corrected input. The complete degrees are bounded before the connected
order sum, and the latter uses absolute mass of the actual correction roots. -/
theorem allWord_correctionDictionary_hasSum_of_rootMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (w : SourceWord)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    let U := vacuumPlanarSpatialTaylorInput f direction x₀
    let K := vacuumPlanarSpatialRestrict V U
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      gc.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let F (r : ℕ) (t : A) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)))
        (r+1))
    (∀ u n (α : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → K u n α x = 0) →
    (∀ n (α : Fin n → JetLeg) (x : Fin n → Pt),
      jetKernelOneStepAlternating (K w n) α x = K w n α x) →
    (∀ k (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → V),
      Summable (fun i => ‖orderedFieldRoot gc K w i (k+2) a (Subtype.val ∘ x)‖)) →
    HasSum (fun r => (w.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ w.length (F r) x₀ (direction ∘ w.get))
      (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w)) := by
  classical
  intro U K C E F hK hAlt hRoot
  have hcoord (n : ℕ) (hn : 2 ≤ n) (he : Even n) (hc : n ≤ 2*cut)
      (α : Fin n → JetLeg) (x : Fin n → V) :
      HasSum (fun r => vacuumPlanarSpatial_correctionOrderRaw gc K w r n α (Subtype.val ∘ x))
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w n α (Subtype.val ∘ x)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have hAbs := hRoot k α x
    have h := (orderedField_eq_tsum_roots_of_summable gc K w (k+2) α
      (Subtype.val ∘ x) hAbs).symm ▸ hAbs.of_norm.hasSum
    have hx : ∀ j, (Subtype.val ∘ x) j ∈ V := fun j => (x j).property
    simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx]
    exact vacuumPlanarSpatial_correctionGrouped_hasSum gc K w cut k he hc α (Subtype.val ∘ x)
      (hK w) (hAlt (k+2) α (Subtype.val ∘ x)) h
  have hpoly :
      HasSum (fun r => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
        (vacuumPlanarSpatial_correctionOrderRaw gc K w r))
        (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
          (vacuumPlanarSpatialRestrict V (orderedField gc K) w)) := by
    unfold vacuumPlanarSpatial_rawPolynomial
    apply hasSum_sum
    intro a _
    obtain ⟨hc, hn, he⟩ := Finset.mem_filter.mp a.1.property
    have h := hcoord a.1.val hn he (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
      (fun j => (a.2 j).1) (fun j => (a.2 j).2)
    exact (h.mul_left ((a.1.val.factorial : ℂ)⁻¹)).smul_const _
  exact hpoly.congr_fun (fun r =>
    (vacuumPlanarSpatial_orderTaylor_eq_correctionOrderRaw_of_cutoff gc V cut ix r hcut w f
      x₀ direction hf hK))

end TiltedIsing.Impl.RG.Packet3

