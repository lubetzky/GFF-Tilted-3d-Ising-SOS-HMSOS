-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedContractionReflection
import all TiltedIsing.Impl.Reference.GMT17NativeHorizontalBare
import all TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import TiltedIsing.External.Defs.GMT17PrintedBareEndpointWords
import Mathlib.Tactic

/-! # Reflection of phased bare endpoints before signed contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Horizontal reflection of a bare contour shifts its first physical
bond to this offset from the reflected placement. -/
@[expose] def BareEndpoint.horizontalShift : BareEndpoint → Position
  | .plaquette => (0, -1)
  | .contour true k => (0, -((k + 2 : ℕ) : ℤ))
  | .contour false _ => (0, -1)

private def BareEndpoint.horizontalSlots (e : BareEndpoint) :
    Equiv.Perm (Fin (2 * (e.degree + 1))) :=
  match e with
  | .plaquette => reverseBondOrder 2
  | .contour true k => reverseBondOrder (k + 3)
  | .contour false k => reverseBondEndpoints (k + 3)

private theorem BareEndpoint.horizontal_sites (e : BareEndpoint) (x : Position)
    (i : Fin (2 * (e.degree + 1))) :
    reflectY (x + e.sites i) = reflectY x + e.horizontalShift + e.sites (e.horizontalSlots i) := by
  cases e with
  | plaquette =>
    change Fin 4 at i
    have hoff (i : Fin 4) : plaquetteOffset i = contourOffset true 2 i := by
      fin_cases i <;> decide
    change reflectY (x + plaquetteOffset i) =
      reflectY x + (0, -1) + plaquetteOffset (reverseBondOrder 2 i)
    rw [hoff, hoff]
    exact reflectY_contourOffset true 2 x i
  | contour b k =>
    cases b
    · change reflectY (x + contourOffset false (k + 3) i) =
        reflectY x + (0, -1) + contourOffset false (k + 3) (reverseBondEndpoints (k + 3) i)
      exact reflectY_contourOffset false (k + 3) x i
    · change reflectY (x + contourOffset true (k + 3) i) =
        reflectY x + (0, -((k + 2 : ℕ) : ℤ)) +
          contourOffset true (k + 3) (reverseBondOrder (k + 3) i)
      have h : reflectedContourShift true (k + 3) = (0, -((k + 2 : ℕ) : ℤ)) := by
        simp only [reflectedContourShift, ite_true, show k + 3 - 1 = k + 2 by omega]
      simpa only [ite_true, h] using (reflectY_contourOffset true (k + 3) x i)

private theorem BareEndpoint.horizontal_weight (a : ℝ) (e : BareEndpoint) :
    star (e.activity a) * ((e.horizontalSlots.sign : ℤ) : ℂ) = e.activity a := by
  let c : ℝ := Real.exp a - 1
  cases e with
  | plaquette =>
    change star (2 * (c : ℂ)) * (((reverseBondOrder 2).sign : ℤ) : ℂ) = 2 * (c : ℂ)
    rw [reverseBondOrder_sign]
    simp only [star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal, Units.val_one,
      Int.cast_one, mul_one]
    exact mul_comm _ _
  | contour b k =>
    cases b
    · change star ((-1 : ℂ) ^ (k + 3) * (c : ℂ) ^ (k + 2) * Complex.I ^ (k + 3)) *
        (((reverseBondEndpoints (k + 3)).sign : ℤ) : ℂ) =
          (-1 : ℂ) ^ (k + 3) * (c : ℂ) ^ (k + 2) * Complex.I ^ (k + 3)
      rw [reverseBondEndpoints_sign]
      simp only [star_mul, star_pow, star_neg, star_one, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
      calc
        _ = (-1 : ℂ) ^ (k + 3) * (c : ℂ) ^ (k + 2) *
            ((-Complex.I) ^ (k + 3) * (-1) ^ (k + 3)) := by ring
        _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]
    · change star ((-1 : ℂ) ^ (k + 3) * (c : ℂ) ^ (k + 2) * 1 ^ (k + 3)) *
        (((reverseBondOrder (k + 3)).sign : ℤ) : ℂ) =
          (-1 : ℂ) ^ (k + 3) * (c : ℂ) ^ (k + 2) * 1 ^ (k + 3)
      rw [reverseBondOrder_sign]
      simp only [star_mul, star_pow, star_neg, star_one, Complex.star_def, Complex.conj_ofReal,
        Units.val_one, Int.cast_one, one_pow, mul_one]
      exact mul_comm _ _

/-- The reflected bare word agrees with the shifted original contour on
every alternating test. Reversal of the vertical bonds supplies the sign
of the conjugated prefactor. -/
theorem printedBareEndpoint_horizontal_response (a : ℝ) (e : BareEndpoint) (x : Position)
    (R : PlaneField [⋀^Fin (2 * (e.degree + 1))]→ₗ[ℂ] ℂ) :
    TreeWords.response ((e.words a x).map printedHorizontalWord) e.degree R.toMultilinearMap =
      (e.words a (reflectY x + e.horizontalShift)).response e.degree R.toMultilinearMap := by
  classical
  simp only [BareEndpoint.words, List.map_cons, List.map_nil, TreeWords.response, List.sum_cons,
    List.sum_nil, add_zero, printedHorizontalWord, dite_true]
  have he : (printedHorizontalField ∘ fun i => bareFieldAt (x + e.sites i)) =
      (fun i => bareFieldAt ((reflectY x + e.horizontalShift) + e.sites i)) ∘ e.horizontalSlots := by
    funext i
    simp only [Function.comp_apply, printedHorizontalField_bareFieldAt, BareEndpoint.horizontal_sites]
  rw [he]
  let F (i : Fin (2 * (e.degree + 1))) :=
    bareFieldAt (reflectY x + e.horizontalShift + e.sites i)
  change star (e.activity a) * R (F ∘ e.horizontalSlots) = e.activity a * R F
  rw [R.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul,
    ← mul_assoc, BareEndpoint.horizontal_weight]

end TiltedIsing.Impl.Reference.GMT17Printed
