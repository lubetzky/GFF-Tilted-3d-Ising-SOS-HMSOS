-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPinnedBochner
public import TiltedIsing.Impl.RG.ReferenceDensityQuotientCumulant
import Mathlib.Tactic

/-! # Exact signed readout of the ordered coefficient on pinned Haar -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Relative quotient source positions read from all bare coordinates. -/
@[expose] def referenceDensityRelativeSourcePositions
    {G : Type*} [Sub G] {r m : ℕ} (a : Fin m) (z : Fin (2*r+m) → G)
    (i : Fin 0 ⊕ Fin m) : G :=
  Sum.elim Fin.elim0 (fun j => z (referenceUV_bareSource j) - z (referenceUV_bareSource a)) i

/-- Pairing the actual ordered coefficient with a periodic test yields
the integral of the exact quotient cumulant in its pinned law. -/
theorem referenceDensityOrderedMeasure_pair_eq_quotient
    {r m : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (a : Fin m)
    (ψ : ((Fin 0 ⊕ Fin m) → ReferenceUVSquareTorus L) → ℝ) (hψ : Continuous ψ)
    (hb : ∀ z, ‖ψ z‖ ≤ 1) :
    let ψ' : ((Fin 0 ⊕ Fin m) → ℝ × ℝ) → ℝ :=
      fun x => ψ (fun i => referenceUV_toSquareTorus L (x i))
    let ν := referenceUV_pinnedHaar (volume : Measure (ReferenceUVSquareTorus L))
      (referenceUV_bareSource a : Fin (2*r+m))
    (∫ᵛ z, ψ' z ∂•(referenceUV_torusOrderedCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (Sum.inr a))) =
      ((((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) * (-1 : ℂ)^m) *
        ∫ z, (ψ (referenceDensityRelativeSourcePositions a z) •
          referenceDensityQuotientCumulant L hL M h n χ z) *
          (∏ i : Fin r, v (z (referenceUV_barePair i 0) - z (referenceUV_barePair i 1))) ∂ν := by
  intro ψ' ν
  let I := Fin 0 ⊕ Fin m
  let Q (x : ReferenceUVBarePositions r m) i := referenceUV_toSquareTorus L (x i)
  have hm : Measurable ψ' := hψ.measurable.comp (Measurable.of_eval fun i =>
    (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i))
  let F := fun z : Fin (2*r+m) → ReferenceUVSquareTorus L =>
    ψ (referenceDensityRelativeSourcePositions a z) •
      referenceDensityQuotientCumulant L hL M h n χ z
  have hpositions : Continuous (referenceDensityRelativeSourcePositions
      (G := ReferenceUVSquareTorus L) (r := r) a) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact i.elim0
    | inr i =>
      change Continuous (fun z : Fin (2*r+m) → ReferenceUVSquareTorus L =>
        z (referenceUV_bareSource i) - z (referenceUV_bareSource a))
      exact (continuous_apply (referenceUV_bareSource (r := r) i)).sub
        (continuous_apply (referenceUV_bareSource (r := r) a))
  have hF : Continuous F := by
    unfold F
    simp only [Complex.real_smul]
    exact (Complex.continuous_ofReal.comp (hψ.comp hpositions)).mul
      (referenceDensityQuotientCumulant_continuous L hL M h n χ)
  let site (x : ReferenceUVBarePositions r m) : I → ℝ × ℝ :=
    Sum.elim Fin.elim0 (fun i => x (referenceUV_bareSource i))
  let D := referenceUV_bareFourierCumulantCoord (r := r) L hL χ M h n
    (∅ : Finset (Fin (2*0))) (fun _ _ => 0)
  let μ := referenceUV_barePinnedMeasure L v (referenceUV_bareSource a : Fin (2*r+m))
  have hpoint (x : ReferenceUVBarePositions r m) :
      ψ' (referenceUV_reanchor (Sum.inr a) (site x)) • D x = (-1 : ℂ)^m * F (Q x) := by
    have hs : (fun i => referenceUV_toSquareTorus L (referenceUV_reanchor (Sum.inr a) (site x) i)) =
        referenceDensityRelativeSourcePositions a (Q x) := by
      funext i
      cases i with
      | inl i => exact i.elim0
      | inr i => rfl
    have hsign : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_pow]; simp
    dsimp only [ψ', F]
    rw [hs, referenceDensityQuotientCumulant_onLift L hL M h n χ x]
    change _ • D x = _
    simp only [Complex.real_smul]
    linear_combination -(ψ (referenceDensityRelativeSourcePositions a (Q x)) : ℂ) * D x * hsign
  have hpair := referenceDensityOrderedMeasure_pair_eq_pinnedCumulant (r := r)
    L hL v hv χ M h n a ψ' hm (fun x => hb _)
  rw [hpair]
  change ((((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) *
    ∫ᵛ x, ψ' (referenceUV_reanchor (Sum.inr a) (site x)) • D x
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  simp_rw [hpoint]
  have hsign : (-1 : ℂ)^m = (((-1 : ℝ)^m : ℝ) : ℂ) := by norm_cast
  have hsmul : (fun x => (-1 : ℂ)^m * F (Q x)) = fun x => ((-1 : ℝ)^m) • F (Q x) := by
    simp only [Complex.real_smul, ← hsign]
  rw [hsmul, VectorMeasure.integral_fun_smul, Complex.real_smul, ← hsign, ← mul_assoc]
  exact congrArg (_ * ·) (referenceDensityBarePinnedMeasure_integral_quotient L v hv
    (referenceUV_bareSource a) F hF)

end TiltedIsing.Impl.RG
