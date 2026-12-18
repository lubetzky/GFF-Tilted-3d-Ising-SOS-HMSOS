-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusComplexFourierUniqueness
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # Fourier determination in the lift

Absorb the common half-integer part of the fermion momenta into a
unit-modulus density. The measurable section of the quotient recovers
the original measure, so this argument also applies to collision mass.
-/

public section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The normalized periodic coordinates of a configuration on the lift. -/
@[expose] noncomputable def referenceUV_unitTorusCoordinates {I : Type*} (L : ℝ)
    (x : I → ℝ × ℝ) : UnitAddTorus (I × Bool) :=
  fun i => ((if i.2 then (x i.1).1 / L else (x i.1).2 / L : ℝ) : UnitAddCircle)

theorem referenceUV_unitTorusCoordinates_measurable {I : Type*} (L : ℝ) :
    Measurable (referenceUV_unitTorusCoordinates (I := I) L) := by
  apply Measurable.of_eval
  rintro ⟨i, b⟩
  have hi : Measurable (fun x : I → ℝ × ℝ => x i) := measurable_pi_apply i
  cases b
  · change Measurable (fun x : I → ℝ × ℝ => (((x i).2 / L : ℝ) : UnitAddCircle))
    exact (AddCircle.measurable_mk' (a := (1 : ℝ))).comp (hi.snd.div_const L)
  · change Measurable (fun x : I → ℝ × ℝ => (((x i).1 / L : ℝ) : UnitAddCircle))
    exact (AddCircle.measurable_mk' (a := (1 : ℝ))).comp (hi.fst.div_const L)

/-- Recover the central representative in each slot of a normalized
configuration. -/
@[expose] noncomputable def referenceUV_unitTorusLift {I : Type*} (L : ℝ) [hL : Fact (0 < L)]
    (y : UnitAddTorus (I × Bool)) : I → ℝ × ℝ :=
  let e := AddCircle.homeomorphAddCircle L (1 : ℝ) hL.out.ne' one_ne_zero
  fun i => referenceUV_squareCellLift L (e.symm (y (i, true)), e.symm (y (i, false)))

theorem referenceUV_unitTorusLift_measurable {I : Type*} (L : ℝ) [hL : Fact (0 < L)] :
    Measurable (referenceUV_unitTorusLift (I := I) L) := by
  let e := AddCircle.homeomorphAddCircle L (1 : ℝ) hL.out.ne' one_ne_zero
  exact Measurable.of_eval fun i => (referenceUV_squareCellLift_measurable L).comp
    ((e.symm.continuous.measurable.comp (measurable_pi_apply (i, true))).prodMk
      (e.symm.continuous.measurable.comp (measurable_pi_apply (i, false))))

theorem referenceUV_unitTorusLift_coordinates {I : Type*} (L : ℝ) [hL : Fact (0 < L)]
    (x : I → ℝ × ℝ) :
    referenceUV_unitTorusLift L (referenceUV_unitTorusCoordinates L x) =
      fun i => referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) := by
  let e := AddCircle.homeomorphAddCircle L (1 : ℝ) hL.out.ne' one_ne_zero
  have he (a : ℝ) : e.symm ((a / L : ℝ) : UnitAddCircle) = (a : AddCircle L) := by
    apply e.injective
    rw [e.apply_symm_apply, show e (a : AddCircle L) = ((a * (L⁻¹ * 1) : ℝ) : UnitAddCircle)
      from AddCircle.homeomorphAddCircle_apply_mk _ _ _ _ _]
    simp [div_eq_mul_inv]
  funext i
  change referenceUV_squareCellLift L
    (e.symm (((x i).1 / L : ℝ) : UnitAddCircle), e.symm (((x i).2 / L : ℝ) : UnitAddCircle)) = _
  rw [he, he]
  rfl

/-- The fixed half-integer phase removed from the fermionic Fourier tests. -/
@[expose] noncomputable def referenceUV_liftFourierTwist {f q : ℕ} (L : ℝ)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / L * ∑ i : Fin f,
    ((x (.inl i)).1 + (x (.inl i)).2) : ℝ) : ℂ))

theorem referenceUV_liftFourierTwist_continuous {f q : ℕ} (L : ℝ) :
    Continuous (referenceUV_liftFourierTwist (f := f) (q := q) L) := by
  unfold referenceUV_liftFourierTwist
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply (Sum.inl i)).fst.add
        (continuous_apply (Sum.inl i)).snd))))

theorem referenceUV_liftFourierTwist_norm {f q : ℕ} (L : ℝ)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    ‖referenceUV_liftFourierTwist L x‖ = 1 := by
  rw [referenceUV_liftFourierTwist, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Fourier tests multiplied by any fixed measurable unit-modulus phase
determine finite measures supported on a measurable section of the
normalized quotient coordinates. -/
theorem referenceUV_liftKernel_ext_of_twistedFourierTests
    {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ ν : VectorMeasure X ℂ} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (Q : X → UnitAddTorus I) (hQ : Measurable Q) (s : UnitAddTorus I → X) (hs : Measurable s)
    (hμ : ∀ᵐ x ∂μ.variation, s (Q x) = x) (hν : ∀ᵐ x ∂ν.variation, s (Q x) = x)
    (w : X → ℂ) (hw : Measurable w) (hwn : ∀ x, ‖w x‖ = 1)
    (h : ∀ p : I → ℤ,
      (∫ᵛ x, mFourier p (Q x) * w x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        (∫ᵛ x, mFourier p (Q x) * w x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    μ = ν := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (η : VectorMeasure X ℂ) := (η.withDensity w B).map Q
  have hi (η : VectorMeasure X ℂ) [IsFiniteMeasure η.variation] : η.Integrable w :=
    Integrable.of_bound hw.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => le_of_eq (hwn x))
  have hfin (η : VectorMeasure X ℂ) [IsFiniteMeasure η.variation] :
      IsFiniteMeasure (A η).variation := by
    have : IsFiniteMeasure (η.withDensity w B).variation :=
      referenceUV_withComplexDensity_finiteVariation η w (hi η)
    unfold A
    infer_instance
  have := hfin μ
  have := hfin ν
  have he : A μ = A ν := by
    apply referenceUV_torusKernel_ext_of_complexFourierTests
    intro p
    let g : UnitAddTorus I → ℂ := mFourier p
    have hp := (mFourier p).norm_coe_le_norm
    rw [show (∫ᵛ x, g x ∂[B; A μ]) = _ from
      referenceUV_pair_weightedPushforward μ w (hi μ) Q hQ g
        (mFourier p).continuous.measurable _ hp,
      show (∫ᵛ x, g x ∂[B; A ν]) = _ from
      referenceUV_pair_weightedPushforward ν w (hi ν) Q hQ g
        (mFourier p).continuous.measurable _ hp]
    exact h p
  ext E hE
  let g : UnitAddTorus I → ℂ := fun y => E.indicator (fun x => (w x)⁻¹) (s y)
  have hg : Measurable g := (hw.inv.indicator hE).comp hs
  have hgn (y) : ‖g y‖ ≤ 1 := by
    by_cases hy : s y ∈ E <;> simp [g, hy, norm_inv, hwn]
  have recover (η : VectorMeasure X ℂ) [IsFiniteMeasure η.variation]
      (hη : ∀ᵐ x ∂η.variation, s (Q x) = x) :
      (∫ᵛ y, g y ∂[B; A η]) = η E := by
    rw [referenceUV_pair_weightedPushforward η w (hi η) Q hQ g hg 1 hgn]
    calc
      (∫ᵛ x, g (Q x) * w x ∂[B; η]) = ∫ᵛ x, E.indicator (fun _ => (1 : ℂ)) x ∂[B; η] := by
        apply VectorMeasure.integral_congr_ae
        filter_upwards [hη] with x hx
        have hne : w x ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact one_ne_zero)
        by_cases hxE : x ∈ E <;> simp [g, hx, hxE, hne]
      _ = η E := by
        rw [VectorMeasure.integral_indicator_const _ hE]
        simp [B, ContinuousLinearMap.mul_apply']
  rw [← recover μ hμ, ← recover ν hν, he]

/-- Fourier uniqueness on the central representatives of the lift. -/
theorem referenceUV_torusLiftKernel_ext_of_twistedFourierTests
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    {μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (hν : ∀ᵐ x ∂ν.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (h : ∀ p : (Fin f ⊕ Fin q) × Bool → ℤ,
      (∫ᵛ x, mFourier p (referenceUV_unitTorusCoordinates L x) * referenceUV_liftFourierTwist L x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      (∫ᵛ x, mFourier p (referenceUV_unitTorusCoordinates L x) * referenceUV_liftFourierTwist L x
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    μ = ν := by
  refine referenceUV_liftKernel_ext_of_twistedFourierTests _
    (referenceUV_unitTorusCoordinates_measurable L) _ (referenceUV_unitTorusLift_measurable L)
    ?_ ?_ _ (referenceUV_liftFourierTwist_continuous L).measurable
    (referenceUV_liftFourierTwist_norm L) h
  · filter_upwards [hμ] with x hx
    rw [referenceUV_unitTorusLift_coordinates]
    exact funext hx
  · filter_upwards [hν] with x hx
    rw [referenceUV_unitTorusLift_coordinates]
    exact funext hx

end TiltedIsing.Impl.RG
