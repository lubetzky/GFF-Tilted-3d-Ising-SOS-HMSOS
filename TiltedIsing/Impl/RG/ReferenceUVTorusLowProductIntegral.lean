-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLowProductProjection
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Projecting the source products under their Haar integrals -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Exterior-degree projection is continuous on the finite algebra. -/
theorem referenceUV_exteriorComponent_continuous {d : ℕ} (f : ℕ) :
    Continuous (referenceUV_exteriorComponent (d := d) f) :=
  continuous_finset_sum _ (fun i _ => ((monomialBasis d).coord i.val).continuous_of_finiteDimensional.smul continuous_const)

/-- A vanishing scalar coordinate makes the degree-zero component vanish. -/
theorem referenceUV_exteriorComponent_zero_of_scalarZero {d : ℕ} (A : Algebra d)
    (hA : (monomialBasis d).coord ∅ A = 0) :
    referenceUV_exteriorComponent 0 A = 0 := by
  apply (monomialBasis d).repr.injective
  ext i
  change (monomialBasis d).coord i (referenceUV_exteriorComponent 0 A) = _
  have hz : (monomialBasis d).repr (0 : Algebra d) i = 0 := by rw [map_zero, Finsupp.zero_apply]
  rw [referenceUV_exteriorComponent_coord, hz]
  by_cases hi : i.card = 0
  · rw [ite_eq_left hi, Finset.card_eq_zero.mp hi, hA]
  · simp only [ite_eq_right hi]

set_option backward.isDefEq.respectTransparency false in
private theorem product_integrable
    {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (A B : ReferenceUVSquareTorus L → Algebra d) (hA : Continuous A) (hB : Continuous B) :
    Integrable (fun z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L =>
      v (z.1-z.2) • (A z.1 * B z.2)) :=
  ((hv.comp (continuous_fst.sub continuous_snd)).smul
    ((hA.comp continuous_fst).mul (hB.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar part of the spatial product uses the two scalar
components throughout the full two-position integral. -/
theorem referenceUV_integral_scalarProduct_eq
    {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (A B : ReferenceUVSquareTorus L → Algebra d) (hA : Continuous A) (hB : Continuous B) :
    let T := ReferenceUVSquareTorus L × ReferenceUVSquareTorus L
    let E := referenceUV_exteriorComponent (d := d) 0
    (monomialBasis d).coord ∅ (∫ z : T, v (z.1-z.2) • (A z.1 * B z.2)) =
      (monomialBasis d).coord ∅ (∫ z : T, v (z.1-z.2) • (E (A z.1) * E (B z.2))) := by
  intro T E
  let R := ((monomialBasis d).coord ∅).toContinuousLinearMap
  have he : Continuous E := referenceUV_exteriorComponent_continuous 0
  change R (∫ z : T, v (z.1-z.2) • (A z.1 * B z.2)) =
    R (∫ z : T, v (z.1-z.2) • (E (A z.1) * E (B z.2)))
  have hi : Integrable (fun z : T => v (z.1-z.2) • (A z.1 * B z.2)) :=
    product_integrable v hv A B hA hB
  have hj : Integrable (fun z : T => v (z.1-z.2) • (E (A z.1) * E (B z.2))) :=
    product_integrable v hv (E ∘ A) (E ∘ B) (he.comp hA) (he.comp hB)
  rw [← R.integral_comp_comm hi, ← R.integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Function.comp_def, map_smul]
  exact congrArg (v (z.1-z.2) • ·) (referenceUV_scalarCoord_mul_eq_scalarComponents (A z.1) (B z.2))

set_option backward.isDefEq.respectTransparency false in
/-- With two outgoing fermions, the spatial source product pairs the
quadratic component of one factor with the scalar component of the
other, with the two orders added before integration. -/
theorem referenceUV_integral_quadraticProduct_eq
    {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (A B : ReferenceUVSquareTorus L → Algebra d) (hA : Continuous A) (hB : Continuous B)
    (he : ∀ z, GrassmannEven (A z))
    (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    let T := ReferenceUVSquareTorus L × ReferenceUVSquareTorus L
    let E := referenceUV_exteriorComponent (d := d)
    (monomialBasis d).coord u (∫ z : T, v (z.1-z.2) • (A z.1 * B z.2)) =
      (monomialBasis d).coord u (∫ z : T, v (z.1-z.2) • (E 0 (A z.1) * E 2 (B z.2))) +
      (monomialBasis d).coord u (∫ z : T, v (z.1-z.2) • (E 2 (A z.1) * E 0 (B z.2))) := by
  intro T E
  let R := ((monomialBasis d).coord u).toContinuousLinearMap
  have hE (f : ℕ) : Continuous (E f) := referenceUV_exteriorComponent_continuous f
  have hi : Integrable (fun z : T => v (z.1-z.2) • (A z.1 * B z.2)) :=
    product_integrable v hv A B hA hB
  have hj : Integrable (fun z : T => v (z.1-z.2) • (E 0 (A z.1) * E 2 (B z.2))) :=
    product_integrable v hv (E 0 ∘ A) (E 2 ∘ B) ((hE 0).comp hA) ((hE 2).comp hB)
  have hk : Integrable (fun z : T => v (z.1-z.2) • (E 2 (A z.1) * E 0 (B z.2))) :=
    product_integrable v hv (E 2 ∘ A) (E 0 ∘ B) ((hE 2).comp hA) ((hE 0).comp hB)
  change R (∫ z : T, v (z.1-z.2) • (A z.1 * B z.2)) =
    R (∫ z : T, v (z.1-z.2) • (E 0 (A z.1) * E 2 (B z.2))) +
    R (∫ z : T, v (z.1-z.2) • (E 2 (A z.1) * E 0 (B z.2)))
  rw [← R.integral_comp_comm hi, ← R.integral_comp_comm hj, ← R.integral_comp_comm hk,
    ← integral_add (R.integrable_comp hj) (R.integrable_comp hk)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Function.comp_def, Pi.add_apply, map_smul, ← smul_add]
  exact congrArg (v (z.1-z.2) • ·)
    (referenceUV_quadraticCoord_mul_eq_scalarQuadraticComponents (A z.1) (B z.2) (he _) u hu)

end TiltedIsing.Impl.RG
