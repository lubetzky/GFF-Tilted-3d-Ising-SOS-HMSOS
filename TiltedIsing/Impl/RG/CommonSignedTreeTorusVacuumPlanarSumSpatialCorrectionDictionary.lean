-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionUnaryOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionRoots
import Mathlib.Tactic

/-! # The labelled positive correction dictionary on the selected section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarCorrectionDictionaryRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance vacuumPlanarCorrectionDictionarySMul (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

private abbrev vacuumPlanarSpatial_correctionOrderFiber : ℕ → Type
  | 0 => Unit ⊕ JetKernelOneStepCanonicalSelfIndex
  | r+1 => JetKernelOneStepColorDatum (r+2)

private def vacuumPlanarSpatial_correctionOrderEquiv :
    (Σ r : ℕ, vacuumPlanarSpatial_correctionOrderFiber r) ≃ OrderedFieldRoot where
  toFun
    | ⟨0,.inl u⟩ => .inl u
    | ⟨0,.inr d⟩ => .inr (.inl d)
    | ⟨r+1,d⟩ => .inr (.inr ⟨r,d⟩)
  invFun
    | .inl u => ⟨0,.inl u⟩
    | .inr (.inl d) => ⟨0,.inr d⟩
    | .inr (.inr ⟨r,d⟩) => ⟨r+1,d⟩
  left_inv := by
    rintro ⟨r,d⟩
    cases r with
    | zero => cases d <;> rfl
    | succ r => rfl
  right_inv := by
    rintro (u | (d | ⟨r,d⟩)) <;> rfl

private theorem vacuumPlanarSpatial_correctionGrouped_hasSum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : SourceWord → Raw) (w : SourceWord) (cut n : ℕ)
    (he : Even (n+2)) (hn : n+2 ≤ 2*cut)
    (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt)
    (hcut : ∀ k (a : Fin k → JetLeg) (z : Fin k → Pt), 2*cut < k → K w k a z = 0)
    (hAlt : jetKernelOneStepAlternating (K w (n+2)) α x = K w (n+2) α x)
    (hs : HasSum (fun i => orderedFieldRoot g K w i (n+2) α x)
      (orderedField g K w (n+2) α x)) :
    HasSum (fun r => vacuumPlanarSpatial_correctionOrderRaw g K w r (n+2) α x)
      (orderedField g K w (n+2) α x) := by
  let I := vacuumPlanarSpatial_correctionOrderFiber
  let E := vacuumPlanarSpatial_correctionOrderEquiv
  let row (i : OrderedFieldRoot) := orderedFieldRoot g K w i (n+2) α x
  let F (i : Σ r, I r) := row (E i)
  have hF : HasSum F (orderedField g K w (n+2) α x) := E.hasSum_iff.mpr hs
  have hGroup := hF.sigma (fun r => (hF.summable.sigma_factor r).hasSum)
  apply hGroup.congr_fun
  intro r
  cases r with
  | zero =>
    let f (i : Unit ⊕ JetKernelOneStepCanonicalSelfIndex) := F ⟨0,i⟩
    have hf : Summable f := hF.summable.sigma_factor 0
    have hl : Summable (f ∘ Sum.inl) := hf.comp_injective Sum.inl_injective
    have hr : Summable (f ∘ Sum.inr) := hf.comp_injective Sum.inr_injective
    change vacuumPlanarSpatial_correctionOrderRaw g K w 0 (n+2) α x = ∑' i, f i
    rw [Summable.tsum_sum (f := f) hl hr]
    have hu : (∑' i : Unit, f (.inl i)) = f (.inl ()) := by
      rw [tsum_fintype (L := SummationFilter.unconditional Unit), Fintype.sum_unique]
    rw [hu]
    exact (vacuumPlanarSpatial_correctionOrderRaw_zero_eq_carry_add_self_of_cutoff
      g K w cut n he hn α x hcut hAlt)
  | succ r =>
    symm
    change (∑' d : JetKernelOneStepColorDatum (r+2), ((r+2).factorial : ℂ)⁻¹ *
      allocate w K (fun U => sourceRGRawColorContraction g (r+2) d U (n+2) α x)) =
        ((r+2).factorial : ℂ)⁻¹ *
          ∑' d : JetKernelOneStepColorDatum (r+2),
            allocate w K (fun U => sourceRGRawColorContraction g (r+2) d U (n+2) α x)
    exact tsum_mul_left

/-- The labelled positive-degree coefficients of the actual correction
logarithm sum to the exterior polynomial of the spatially restricted
corrected input. The complete degrees are bounded before the connected
order sum, and the latter uses the selected expanded activity mass. -/
theorem vacuumPlanarSpatial_correctionDictionary_hasSum_of_selectedMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (w : SourceWord) (hw : w.length ≤ 2)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀)
    (B : SourceWord → Raw) (T : RGTorusShape) (e : CoefficientRgEdge)
    (hMass : VacuumPlanarExpandedActivityMass gc g B T e) :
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
    (∀ u n α x, ‖U u n α x‖ ≤ ‖B u n α x‖) →
    (∀ u n (α : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → K u n α x = 0) →
    (∀ n (α : Fin n → JetLeg) (x : Fin n → Pt),
      jetKernelOneStepAlternating (K w n) α x = K w n α x) →
    HasSum (fun r => (w.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ w.length (F r) x₀ (direction ∘ w.get))
      (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w)) := by
  classical
  intro U K C E F hU hK hAlt
  have hcoord (n : ℕ) (hn : 2 ≤ n) (he : Even n) (hc : n ≤ 2*cut)
      (α : Fin n → JetLeg) (x : Fin n → V) :
      HasSum (fun r => vacuumPlanarSpatial_correctionOrderRaw gc K w r n α (Subtype.val ∘ x))
        (vacuumPlanarSpatialRestrict V (orderedField gc K) w n α (Subtype.val ∘ x)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have h := (vacuumPlanarSpatial_correctionRoots_hasSum_of_selectedMass gc g B U T e hMass hU
      V w hw k α (Subtype.val ∘ x)).2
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

