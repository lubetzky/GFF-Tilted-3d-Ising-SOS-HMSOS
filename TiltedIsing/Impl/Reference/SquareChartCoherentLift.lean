-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

/-! # Coherent Taylor lifts at the working spatial radius -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Select representatives in incoming spatial units. The image relation
still holds on the original torus, and the additive Steiner tolerance is
one in the scaled chart. The same selection serves both signed inputs. -/
theorem exists_nativeJet_scaledCoherentLift {I : Type*} [Fintype I] (T r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (pin : I) :
    let X := I → ℝ × ℝ
    ∃ u : X → X, Measurable u ∧ (∀ x, u x pin = 0) ∧
      (∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) ∧
      ∀ x, referenceUV_steinerLength (Finset.univ.image (r • u x)) ≤
        referenceUV_steinerLength
          (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1 := by
  classical
  intro X
  obtain ⟨v, hv, hpin, hq, hlen, _⟩ :=
    exists_measurableOrdinarySteinerTuple_lift (r*T) pin 1 zero_lt_one
  let u (x : X) := r⁻¹ • v (r • x)
  have hscale (x : X) : r • u x = v (r • x) := by simp [u, smul_smul, hr.ne']
  refine ⟨u, (hv.comp (measurable_const_smul r)).const_smul r⁻¹, ?_, ?_, ?_⟩
  · intro x
    simp [u, hpin]
  · intro x i
    let a := r • x i - r • x pin
    let n := referenceUV_liftImageIndex (r*T) a (v (r • x) i)
    have he : v (r • x) i = a + referenceUV_imageDisplacement (r*T) n :=
      referenceUV_add_image_of_quotient_eq (r*T) _ _ (hq (r • x) i)
    have hi : r⁻¹ • referenceUV_imageDisplacement (r*T) n = referenceUV_imageDisplacement T n := by
      apply Prod.ext <;> simp [referenceUV_imageDisplacement, ← mul_assoc, hr.ne']
    change referenceUV_toSquareTorus T (r⁻¹ • v (r • x) i) = _
    rw [he, smul_add, hi, referenceUV_toSquareTorus_add_image]
    simp [a, smul_sub, smul_smul, hr.ne', referenceUV_relativeTorusPositions]
  · intro x
    rw [hscale]
    exact (hlen (r • x)).le

/-- A displacement of order `p` on a coherent segment costs `r⁻ᵖ` in
the incoming spatial units. Each extra outgoing derivative supplies
`r/2` in engineering units. -/
theorem nativeJet_scaledCoherentBranch_weight_le
    {I : Type*} [Fintype I] (T r κ : ℝ) [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (pin i : I)
    (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : (I → ℝ × ℝ) → (I → ℝ × ℝ)) (hu : Measurable u)
    (hpin : ∀ x, u x pin = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (r • u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1)
    (k p : ℕ) (m : (I → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖^p) :
    let J := referencePlanar_p115_taylorJetMeasure k μ u m
    (∫⁻ y, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • y) ∂J.variation) ≤
      ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  classical
  intro J
  letI : Nonempty I := ⟨pin⟩
  let W (y : I → ℝ × ℝ) := referencePlanar_steinerWeight κ ((r/2) • y)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
  have hmono (x : I → ℝ × ℝ) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) : W (a • u x) ≤ W (u x) := by
    change referencePlanar_steinerWeight κ ((r/2) • (a • u x)) ≤ _
    rw [smul_comm (r/2) a]
    exact referencePlanar_p115_steinerWeight_smul_le a _ ha.1.le ha.2 hκ.le _
  refine (lintegral_mono (fun y => referencePlanar_torusSteinerWeight_le_planar
    ((r/2)*T) κ hκ.le ((r/2) • y))).trans ?_
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le
    k μ u hu m hm W hW hmono).trans ?_
  have hMeas : Measurable (fun x : I → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (r*T) κ (r • x)) :=
    (referenceUV_torusSteinerWeight_measurable _ _).comp (measurable_const_smul _)
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_mono
  intro x
  let X := Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))
  let N := referenceUV_steinerLength X
  have hN : 0 ≤ N := referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _)
  have hp : (r • u x) pin = 0 := by simp [hpin]
  have hnorm : ‖u x i‖^p = r⁻¹^p * ‖(r • u x) i‖^p := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
  have hhalf : (r/2) • u x = (1/2 : ℝ) • (r • u x) := by
    rw [smul_smul, div_eq_inv_mul, one_div]
  refine (mul_le_mul' (show ‖m x‖ₑ ≤ ENNReal.ofReal (‖u x i‖^p) by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hMoment x)) le_rfl).trans ?_
  dsimp only [W]
  rw [hnorm, ENNReal.ofReal_mul (by positivity), hhalf, mul_assoc]
  refine (mul_le_mul' le_rfl (displacement_pow_mul_halfWeight_le κ hκ
    (r • u x) pin i hp N hN (hℓ x) p)).trans ?_
  rw [← referenceUV_torusSteinerWeight_wrap (r*T) κ pin (r • x)]
  have he : referenceUV_torusSteinerWeight (r*T) κ (referenceUV_wrapReanchor (r*T) pin (r • x)) =
      ENNReal.ofReal (referenceUV_steinerWeight κ X) := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    simp only [X, referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient]
  rw [he]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2*κ*(N+1) = 2*κ + 2*κ*N by ring, Real.exp_add]
  calc
    _ = (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ))) *
        Real.exp (2*κ*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_steinerLength_le_weight κ X) (by positivity)

end TiltedIsing.Impl.Reference.Packet7R1
