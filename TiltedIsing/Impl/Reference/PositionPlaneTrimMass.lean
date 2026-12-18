-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
public import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Plane spatial mass of a pinned Taylor segment -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Translating to the retained pin preserves the planar spatial budget. -/
theorem nativePositionPlanarSteinerWeight_reanchor_le {I : Type*} [Fintype I]
    (κ : ℝ) (hκ : 0 ≤ κ) (pin : I) (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (referenceUV_reanchor pin x) ≤
      referencePlanar_steinerWeight κ x := by
  classical
  let : Nonempty I := ⟨pin⟩
  have h := referencePlanar_steinerWeight_image_le (fun y : ℝ × ℝ => y - x pin)
    (fun a b => (dist_sub_right a b (x pin)).le) (Finset.univ.image x)
    (Finset.univ_nonempty.image x) κ hκ
  apply ENNReal.ofReal_le_ofReal
  change referenceUV_steinerWeight κ (Finset.univ.image (fun i => x i - x pin)) ≤
    referenceUV_steinerWeight κ (Finset.univ.image x)
  simpa only [Finset.image_image, Function.comp_def] using h

/-- The incoming plane weight pays a displacement moment at the outgoing radius. -/
theorem nativePositionPlaneDisplacement_weight_le {I : Type*} [Fintype I]
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (pin i : I) (p : ℕ) (x : I → ℝ × ℝ) :
    ENNReal.ofReal (‖referenceUV_reanchor pin x i‖^p) *
      referencePlanar_steinerWeight κ ((r/2) • referenceUV_reanchor pin x) ≤
      ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
        (κ/2)^(2*p+4) * Real.exp (2*κ))) *
      referencePlanar_steinerWeight κ (r • x) := by
  classical
  let : Nonempty I := ⟨pin⟩
  let u := referenceUV_reanchor (G := ℝ × ℝ) pin
  let X := Finset.univ.image (r • u x)
  let N := referenceUV_steinerLength X
  have hN : 0 ≤ N := referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _)
  have hp : (r • u x) pin = 0 := by simp [u, referenceUV_reanchor]
  have hnorm : ‖u x i‖^p = r⁻¹^p * ‖(r • u x) i‖^p := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
  have hhalf : (r/2) • u x = (1/2 : ℝ) • (r • u x) := by
    rw [smul_smul, div_eq_inv_mul, one_div]
  change ENNReal.ofReal (‖u x i‖^p) * referencePlanar_steinerWeight κ ((r/2) • u x) ≤ _
  rw [hnorm, ENNReal.ofReal_mul (by positivity), hhalf, mul_assoc]
  refine (mul_le_mul' le_rfl (displacement_pow_mul_halfWeight_le κ hκ
    (r • u x) pin i hp N hN (le_add_of_nonneg_right zero_le_one) p)).trans ?_
  have hExp : ENNReal.ofReal (Real.exp (2*κ*N)) ≤ referencePlanar_steinerWeight κ (r • u x) :=
    ENNReal.ofReal_le_ofReal (exp_steinerLength_le_weight κ X)
  have hu : r • u x = referenceUV_reanchor pin (r • x) := by
    funext l
    exact smul_sub r (x l) (x pin)
  rw [hu] at hExp
  have hWbound := hExp.trans (nativePositionPlanarSteinerWeight_reanchor_le κ hκ.le pin (r • x))
  rw [show 2*κ*(N+1) = 2*κ + 2*κ*N by ring, Real.exp_add, ← mul_assoc]
  rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl hWbound

/-- On the plane a Taylor branch can pay its displacement moment with
the factor of two between the incoming and outgoing spatial radii. -/
theorem nativePositionPlaneTaylor_weight_le {I : Type*} [Fintype I]
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (pin i : I)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (k p : ℕ) (mom : (I → ℝ × ℝ) → ℝ) (hm : Measurable mom)
    (hMom : ∀ x, ‖mom x‖ ≤ ‖referenceUV_reanchor pin x i‖^p) :
    let J := referencePlanar_p115_taylorJetMeasure k U (referenceUV_reanchor pin) mom
    (∫⁻ y, referencePlanar_steinerWeight κ ((r/2) • y) ∂J.variation) ≤
      ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
        (κ/2)^(2*p+4) * Real.exp (2*κ))) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation := by
  classical
  intro J
  let : Nonempty I := ⟨pin⟩
  let u := referenceUV_reanchor (G := ℝ × ℝ) pin
  let W (y : I → ℝ × ℝ) := referencePlanar_steinerWeight κ ((r/2) • y)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
  have hmono (x : I → ℝ × ℝ) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) : W (a • u x) ≤ W (u x) := by
    change referencePlanar_steinerWeight κ ((r/2) • (a • u x)) ≤ _
    rw [smul_comm (r/2) a]
    exact referencePlanar_p115_steinerWeight_smul_le a κ ha.1.le ha.2 hκ.le _
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le
    k U u (referenceUV_reanchor_measurable pin) mom hm W hW hmono).trans ?_
  have hMeas : Measurable (fun x : I → ℝ × ℝ => referencePlanar_steinerWeight κ (r • x)) :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_mono
  intro x
  have hMoment : ‖mom x‖ₑ ≤ ENNReal.ofReal (‖u x i‖^p) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hMom x)
  exact (mul_le_mul' hMoment le_rfl).trans
    (nativePositionPlaneDisplacement_weight_le r κ hr hκ pin i p x)

/-- The first-order quartic and marked branches satisfy the same plane
spatial bound, using the pin selected by their trim label. -/
theorem nativePositionFirstTaylorRowP_weight_le {f m : ℕ}
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (i : Fin f × Fin 2) :
    let J := nativePositionFirstTaylorRow (referenceUV_reanchor pin) U i
    (∫⁻ y, referencePlanar_steinerWeight κ ((r/2) • y) ∂J.variation) ≤
      ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ))) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation := by
  intro J
  let u := referenceUV_reanchor (G := ℝ × ℝ) pin
  let mom (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    (![(u x (.inl i.1)).1, (u x (.inl i.1)).2] : Fin 2 → ℝ) i.2
  have h : Measurable (fun x => u x (.inl i.1)) :=
    (measurable_pi_apply (.inl i.1)).comp (referenceUV_reanchor_measurable pin)
  have hm : Measurable mom := by
    obtain ⟨l, k⟩ := i
    fin_cases k
    · exact h.fst
    · exact h.snd
  have hMom (x : (Fin f ⊕ Fin m) → ℝ × ℝ) : ‖mom x‖ ≤ ‖u x (.inl i.1)‖^1 := by
    obtain ⟨l, k⟩ := i
    fin_cases k
    · simpa [mom] using norm_fst_le (u x (.inl l))
    · simpa [mom] using norm_snd_le (u x (.inl l))
  have hMass := nativePositionPlaneTaylor_weight_le r κ hr hκ pin (.inl i.1) U 0 1 mom hm hMom
  norm_num [Nat.factorial_succ] at hMass
  exact hMass

end TiltedIsing.Impl.Reference.Packet7R1
