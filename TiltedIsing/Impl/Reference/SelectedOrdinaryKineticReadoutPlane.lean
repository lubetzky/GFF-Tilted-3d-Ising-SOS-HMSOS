-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Exact finite reconstruction of the prepared kinetic subtraction -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredPairedWord_coord_smul
    (c L T : ℝ) [Fact (0 < T)] (a b : ℂ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (S : Finset (Fin (4*irDim c L))) :
    let F (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
      nativeCenteredRetainedRead c L T a ((basis _).coord S) 2 β (y ∘ Sum.inl)
    (basis _).coord S (nativeCenteredPairedWord c L T a β (b • μ)) =
      b * ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ] := by
  classical
  intro F
  let M := referenceUV_restoreCoefficient T μ
  have : IsFiniteMeasure M.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T μ)
  have hW : (basis _).coord S (nativeCenteredPairedWord c L T a β (b • μ)) =
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; b • M] := by
    rw [nativeCenteredPairedWord, Module.Basis.coord_apply, Module.Basis.repr_sum_self]
    rw [referenceUV_restoreCoefficient_smul]
    rfl
  obtain ⟨hF₀,B,hB⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a ((basis _).coord S) 2 β
  have hF : Measurable F := hF₀.comp
    (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin 2 ⊕ Fin 0))
  rw [hW, coefficientPair_complex_smul M b F hF B (fun y => hB (y ∘ Sum.inl))]
  exact referenceUV_pair_const_mul M F
    (Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall fun y => hB (y ∘ Sum.inl))) b

private theorem kineticRetainedPair_rescale (c L T : ℝ) (a u : ℂ)
    (β : Fin 2 → Bool × Bool) (S : Finset (Fin (4*irDim c L)))
    (M : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let F (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
      nativeCenteredRetainedRead c L T a ((basis _).coord S) 2 β (y ∘ Sum.inl)
    let R := (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; M])
    (-(u^(S.card/2) * R) = -u * R) := by
  intro F R
  by_cases hS : S.card = 2
  · rw [hS]
    norm_num only [Nat.reduceDiv, pow_one, neg_mul]
  · have hzero : F = 0 := by
      funext y
      let v (i : Fin 2) := packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))
      change (basis (irDim c L)).coord S (ExteriorAlgebra.ιMulti ℂ 2 v) = 0
      exact coord_wedge_eq_zero_of_card_ne v S (2*irDim c L) (by omega) hS
    simp only [R, hzero, Pi.zero_apply, VectorMeasure.integral_zero, mul_zero, neg_zero]

private theorem centeredKinetic_sub_eq_paired
    (Q : GMT20Parameters) {c t L : ℝ} (hct : c = 2*t) (ht : 0 < t) (hL : 0 < L)
    [Fact (0 < t*L)] (j : ℕ) (z a : ℂ) (ha : a ≠ 0)
    (hFin : ∀ w, IsFiniteMeasure (nativeCenteredC3KineticCoefficient Q t (t*L) j z a w).variation) :
    let T := t*L
    let μ w := nativeCenteredC3KineticCoefficient Q t T j z a w
    rescaleEven (1+z)⁻¹ (-nativeCenteredKinetic Q c L j z) =
      ∑ w : ℤˣ, nativeCenteredPairedWord c L T a (fun i : Fin 2 => (decide (w = 1), i = 0))
        ((-(1+z)⁻¹) • μ w) := by
  classical
  intro T μ
  apply (basis (irDim c L)).repr.injective
  apply Finsupp.ext
  intro S
  change (basis _).coord S (rescaleEven (1+z)⁻¹ (-nativeCenteredKinetic Q c L j z)) =
    (basis _).coord S (∑ w : ℤˣ, nativeCenteredPairedWord c L T a
      (fun i : Fin 2 => (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • μ w))
  rw [coord_rescaleEven, map_neg, nativeCenteredKinetic_coord_eq_restoredPairings Q hct ht hL j z a ha,
    map_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro w _
  let β (i : Fin 2) : Bool × Bool := (decide (w = 1), decide (i = 0))
  have : IsFiniteMeasure (μ w).variation := hFin w
  rw [centeredPairedWord_coord_smul]
  exact kineticRetainedPair_rescale c L T a (1+z)⁻¹ β S
    (referenceUV_restoreCoefficient T (μ w))

/-- The prepared kinetic subtraction is reconstructed by the two
restored degree-two measures on the incoming mask at every depth.
Both the negative sign and the single inverse divisor are part of the
coefficient. -/
theorem nativeOrdinaryInput_kinetic_test_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let t := c/2
    let T := t*L
    let z := nativeStepRatio D g j
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let μ w := nativeCenteredC3KineticCoefficient Q t T j z a w
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * Q.sqrtDisc, -z * ((w : ℤ) : ℂ) * Q.sqrtDisc))
    (∀ w, IsFiniteMeasure (μ w).variation) →
    (∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) →
    read (rescaleEven (1+z)⁻¹ (-K)) =
      ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T a
        (fun i : Fin 2 => (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • μ w)) := by
  classical
  intro c Q t T z a μ K hFin hmask
  have hc : 0 < c := packet7Radius_pos D
  have ht : 0 < t := half_pos hc
  have hct : c = 2*t := by dsimp only [t]; ring
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (pow_pos ht _) Q.sqrtDisc_pos)).ne')
  have hMaskEq : nativeReceivingLowModeProjection c L j K =
      nativeReceivingLowModeProjection c L j (nativeCenteredKinetic Q c L j z) :=
    masked_localKinetic_eq Q hc L j z
  have hReadEq (Y : Alg (irDim c L)) : read (rescaleEven (1+z)⁻¹
      (nativeReceivingLowModeProjection c L j Y)) = read (rescaleEven (1+z)⁻¹ Y) := by
    rw [← show nativeReceivingLowModeProjection c L j (rescaleEven (1+z)⁻¹ Y) =
      rescaleEven (1+z)⁻¹ (nativeReceivingLowModeProjection c L j Y) from torus_rescale _ _ _, hmask]
  rw [map_neg (rescaleEven _), map_neg read, ← hReadEq K, hMaskEq, hReadEq, ← map_neg read,
    ← map_neg (rescaleEven _)]
  rw [centeredKinetic_sub_eq_paired Q hct ht hL j z a ha hFin, map_sum]

/-- The prepared kinetic subtraction is reconstructed by the two
restored degree-two measures on the same incoming mask at depth one.
Both the negative sign and the single inverse divisor are part of the
coefficient. -/
theorem nativeOrdinaryFirstInput_kinetic_test_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let t := c/2
    let T := t*L
    let z := nativeStepRatio D g 1
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let μ w := nativeCenteredC3KineticCoefficient Q t T 1 z a w
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * Q.sqrtDisc, -z * ((w : ℤ) : ℂ) * Q.sqrtDisc))
    (∀ w, IsFiniteMeasure (μ w).variation) →
    (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
    read (rescaleEven (1+z)⁻¹ (-K)) =
      ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T a
        (fun i : Fin 2 => (decide (w = 1), i = 0)) ((-(1+z)⁻¹) • μ w)) :=
  nativeOrdinaryInput_kinetic_test_eq D g 1 hL read

end TiltedIsing.Impl.Reference.Packet7R1
