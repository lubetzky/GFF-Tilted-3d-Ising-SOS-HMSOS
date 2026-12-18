-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # Field division in pretrim engineering units -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Field division leaves the incoming spatial weight intact. The degree
reserve changes by `√(‖d‖/2)`, and a derivative or source retained in the
output pays a factor of one half in the new engineering units. -/
theorem nativeJetMass_pretrim_fieldDivision
    {f m : ℕ} (hf : Even f) (T κ ρ r : ℝ) [Fact (0 < r*T)]
    (hρ : 0 ≤ ρ) (hr : 0 < r) (d : ℂ) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ (r/2) r dirs (d^(f/2) • U) =
      ENNReal.ofReal ((4/r^2) * (1/2)^(ordinaryJetOrder dirs + m)) *
        (ENNReal.ofReal ((ρ * Real.sqrt (‖d‖/2))^f *
          (Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m)) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂U.variation) := by
  let k := ordinaryJetOrder dirs + m
  unfold nativeJetMass
  change ENNReal.ofReal (ρ^f * (Real.sqrt (r/2))^f * (r/2)^k / (r/2)^2) * _ =
    ENNReal.ofReal ((4/r^2) * (1/2)^k) * (ENNReal.ofReal (_ * r^k) * _)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hs (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)^f = x^(f/2) := by
    obtain ⟨n, hn⟩ := hf
    have he : f = 2*n := by omega
    rw [he, pow_mul, Real.sq_sqrt hx, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [mul_pow, hs (r/2) (by positivity), hs r hr.le, hs (‖d‖/2) (by positivity),
    div_pow (r : ℝ), div_pow (r : ℝ), div_pow (‖d‖ : ℝ), div_pow (r : ℝ),
    div_pow (1 : ℝ), one_pow]
  field_simp [hr.ne']
  ring

/-- For an unlabelled ordinary coefficient the field-unit conversion
needs only the factor four from the engineering area denominator. -/
theorem ordinaryJetMass_pretrim_fieldDivision_nil
    {f : ℕ} (hf : Even f) (T κ ρ r : ℝ) [Fact (0 < r*T)]
    (hρ : 0 ≤ ρ) (hr : 0 < r) (d : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ordinaryJetMass T κ ρ (r/2) r (fun _ => []) (d^(f/2) • U) =
      ENNReal.ofReal (4/r^2) *
        (ENNReal.ofReal ((ρ * Real.sqrt (‖d‖/2))^f * (Real.sqrt r)^f) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂U.variation) := by
  simpa only [nativeJetMass_zeroSources, ordinaryJetOrder, List.length_nil, Finset.sum_const_zero,
    Nat.add_zero, pow_zero, mul_one] using
      nativeJetMass_pretrim_fieldDivision hf T κ ρ r hρ hr d (fun _ => []) U

/-- Every incoming derivative is either retained or charged to one
contracted endpoint. The placement equivalence gives this equality
before any tree or residual-minor estimate is used. -/
theorem ordinaryJetOrder_eq_retained_add_contracted
    {I : Type*} [Fintype I] {f : I → ℕ} {p q n : ℕ}
    (pick : Fin p ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    (∑ i, ordinaryJetOrder (dirs i)) =
      ordinaryJetOrder (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2) +
        (ordinaryJetOrder (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) +
         ordinaryJetOrder (fun i => dirs (pick (.inr (.inr i))).1 (pick (.inr (.inr i))).2)) := by
  classical
  simpa only [ordinaryJetOrder, Fintype.sum_sigma, Fintype.sum_sum_type] using
    (pick.sum_comp (fun a : Σ i, Fin (f i) => (dirs a.1 a.2).length)).symm

end TiltedIsing.Impl.Reference.Packet7R1
