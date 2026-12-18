-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import all TiltedIsing.Impl.Reference.ContinuumPinnedPair
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Coordinate reconstruction for even restored ordinary words -/

public section

open MeasureTheory
open scoped BigOperators Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedRead_haar_eq_of_neutral
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (h : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    {f : ℕ} (β : Fin f → Bool × Bool) (x : Fin f → ℝ × ℝ) :
    let F := nativeCenteredRetainedRead c L T a ((basis _).coord u) f β
    (∫ t : ReferenceUVSquareTorus T, F (fun i => x i + referenceUV_squareCellLift T t)) =
      (T : ℂ)^2 * F x := by
  intro F
  have hF (t : ReferenceUVSquareTorus T) :
      F (fun i => x i + referenceUV_squareCellLift T t) = F x :=
    nativeCenteredRetainedRead_coord_translate_of_neutral c L T a u h f β x _
  simp only [hF, integral_const, measureReal_def,
    referenceUV_squareTorus_haarArea T Fact.out, ENNReal.toReal_ofReal (sq_nonneg T),
    Complex.real_smul, Complex.ofReal_pow]

private theorem retainedRead_haar_eq_zero_of_nonneutral
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (z : ℝ × ℝ) (hz : (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) ≠ 1)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (x : Fin f → ℝ × ℝ) :
    let F := nativeCenteredRetainedRead c L T a ((basis _).coord u) f β
    (∫ t : ReferenceUVSquareTorus T, F (fun i => x i + referenceUV_squareCellLift T t)) = 0 := by
  intro F
  let G (t : ReferenceUVSquareTorus T) := F (fun i => x i + referenceUV_squareCellLift T t)
  let χ := ∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l
  let q := referenceUV_toSquareTorus T z
  have hshift (t : ReferenceUVSquareTorus T) : G (t+q) = χ * G t := by
    let y := referenceUV_squareCellLift T t + z
    have hq : referenceUV_toSquareTorus T (referenceUV_squareCellLift T (t+q)) =
        referenceUV_toSquareTorus T y := by
      rw [referenceUV_squareCellLift_quotient]
      unfold y
      have hAdd (v w : ℝ × ℝ) :
          referenceUV_toSquareTorus T (v+w) =
            referenceUV_toSquareTorus T v + referenceUV_toSquareTorus T w :=
        Prod.ext (AddCircle.coe_add T v.1 w.1) (AddCircle.coe_add T v.2 w.2)
      rw [hAdd, referenceUV_squareCellLift_quotient]
    have himg := referenceUV_add_image_of_quotient_eq T y
      (referenceUV_squareCellLift T (t+q)) hq
    change F (fun i => x i + referenceUV_squareCellLift T (t+q)) = _
    rw [himg]
    simp_rw [← add_assoc]
    change (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
      (fun i => packet7C3RetainedPositionProbe c L T a (β i)
        (x i + y + referenceUV_imageDisplacement T _))) = _
    rw [nativeCenteredRetainedWord_add_image_of_even hf c L T Fact.out a β (fun i => x i+y)]
    change F (fun i => x i+y) = _
    simp_rw [y, ← add_assoc]
    exact nativeCenteredRetainedRead_coord_translate c L T a u f β
      (fun i => x i + referenceUV_squareCellLift T t) z
  have hHaar : (volume : Measure (ReferenceUVSquareTorus T)).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddRightInvariant
    infer_instance
  have h := integral_add_right_eq_self (μ := (volume : Measure (ReferenceUVSquareTorus T))) G q
  rw [show (fun t => G (t+q)) = fun t => χ * G t from funext hshift, integral_const_mul] at h
  change (∫ t, G t) = 0
  apply (mul_eq_zero.mp (show (χ-1) * (∫ t, G t) = 0 by rw [sub_mul, one_mul, h, sub_self])).resolve_left
  exact sub_ne_zero.mpr hz

/-- Signed Haar restoration of an even word leaves precisely its neutral
coordinates. For a neutral coordinate its magnitude and sign are those of
one pinned pairing times one physical area. -/
theorem nativeCenteredPairedWord_coord_eq_haarNeutral
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let F x := nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (x ∘ Sum.inl)
    (basis _).coord u (nativeCenteredPairedWord c L T a β U) =
      if ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1 then
        (T : ℂ)^2 * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
      else 0 := by
  classical
  intro F
  obtain ⟨hm, B, hB⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a ((basis _).coord u) f β
  have hFm : Measurable F :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin 0))
  have hFb (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖F x‖ ≤ B := hB _
  have hcoord : (basis _).coord u (nativeCenteredPairedWord c L T a β U) =
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
    simp only [nativeCenteredPairedWord, Module.Basis.coord_apply]
    rw [(basis (irDim c L)).repr_sum_self]
    rfl
  rw [hcoord, referenceUV_restoreCoefficient_complexPair T U F hFm B hFb]
  have hrs (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) (t : ReferenceUVSquareTorus T) :
      F (referenceUV_restoreLift T (t,x)) * referenceUV_liftSign
          (referenceUV_restoreLiftImages T (t,x)) =
        F (fun i => x i + referenceUV_squareCellLift T t) := by
    have h := congrArg ((basis _).coord u)
      (nativeCenteredRetainedWord_restore_sign c L T Fact.out a β (t,x))
    simpa only [map_smul, smul_eq_mul, F, nativeCenteredRetainedRead,
      Function.comp_apply, mul_comm] using h
  simp_rw [hrs]
  by_cases h : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1
  · rw [ite_eq_left h]
    simp_rw [show ∀ x : (Fin f ⊕ Fin 0) → ℝ × ℝ,
      (∫ t : ReferenceUVSquareTorus T, F (fun i => x i + referenceUV_squareCellLift T t)) =
        (T : ℂ)^2 * F x from fun x =>
          retainedRead_haar_eq_of_neutral c L T a u h β (x ∘ Sum.inl)]
    let m := U.variation
    let d := ComplexMeasure.rnDeriv U m
    have hd : Integrable d m := ComplexMeasure.integrable_rnDeriv U m
    have hU : m.withDensityᵥ d = U := complex_withDensity_rnDeriv_variation U
    rw [← hU, referenceUV_pair_withDensityᵥ m d hd F hFm B hFb,
      referenceUV_pair_withDensityᵥ m d hd _ (hFm.const_mul _) (‖(T : ℂ)^2‖ * B)
        (fun x => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hFb x) (norm_nonneg _))),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  · rw [ite_eq_right h]
    obtain ⟨z,hz⟩ := not_forall.mp h
    simp_rw [show ∀ x : (Fin f ⊕ Fin 0) → ℝ × ℝ,
      (∫ t : ReferenceUVSquareTorus T, F (fun i => x i + referenceUV_squareCellLift T t)) = 0
      from fun x => retainedRead_haar_eq_zero_of_nonneutral c L T a u z hz hf β (x ∘ Sum.inl)]
    exact VectorMeasure.integral_zero

end TiltedIsing.Impl.Reference.Packet7R1
