-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import all TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Engineering price of the ordinary mass contact -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem quadraticContactSign_noDerivatives_eq_zero
    (β γ : Fin 2 → Bool × Bool) (d : Fin 2 → List (Fin 2))
    (h : ordinaryJetOrder d ≠ 0) :
    nativePositionQuadraticContactSign β γ d (fun _ => []) = 0 := by
  classical
  have hn : ¬ (d 0 = [] ∧ d 1 = []) := by
    intro he
    exact h (by simp [ordinaryJetOrder, Fin.sum_univ_two, he.1, he.2])
  have hn' : ¬ (d 1 = [] ∧ d 0 = []) := fun he => hn he.symm
  have hf : d ≠ fun _ => [] := fun he => hn
    ⟨congrFun he 0, congrFun he 1⟩
  have hf' : (fun i => d (Equiv.swap 0 1 i)) ≠ fun _ => [] := fun he => hn'
    ⟨by simpa only [Equiv.swap_apply_left] using congrFun he 0,
      by simpa only [Equiv.swap_apply_right] using congrFun he 1⟩
  simp only [nativePositionQuadraticContactSign, hf, hf', hn,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hn', ite_eq_right, not_false_eq_true,
    neg_zero]
  split_ifs <;> rfl

private theorem quadraticMassContact_eq
    {dirs : Fin 2 → List (Fin 2)} (tr : NativePositionTrim 2 0 dirs)
    (G : NativePositionTrimGeometry) (β γ : Fin 2 → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativePositionContactAmplitude (m := 0) tr G β ζ μ (.inl (γ,none)) =
      if ordinaryJetOrder dirs = 0 then
        ζ⁻¹ * (nativePositionQuadraticContactSign β γ (fun _ => []) (fun _ => []) *
          nativePositionQuadraticContact G μ)
      else 0 := by
  classical
  have hdeg : (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl (γ,none)) := rfl
  unfold nativePositionContactAmplitude
  rw [dite_eq_left hdeg]
  change ζ⁻¹ ^ (2/2 : ℕ) * (((tr.contactAmplitudes G μ).map fun (d,a) =>
    nativePositionQuadraticContactSign β γ d (fun _ => []) * a).sum) = _
  simp only [show 2 / 2 = (1 : ℕ) by decide, pow_one]
  cases tr with
  | keep h =>
    have hn : ordinaryJetOrder dirs ≠ 0 := by omega
    simp [NativePositionTrim.contactAmplitudes, hn]
  | quadratic _ _ hd =>
    have hs (j : Fin 2) :
        ordinaryJetOrder (nativePositionQuadraticContactDirs (some (1,j))) ≠ 0 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    simp only [hd, ite_true, NativePositionTrim.contactAmplitudes, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, quadraticContactSign_noDerivatives_eq_zero _ _ _ (hs _),
      zero_mul, add_zero]
    rfl
  | slope _ _ hd =>
    have hn : ordinaryJetOrder dirs ≠ 0 := by omega
    simp [NativePositionTrim.contactAmplitudes, quadraticContactSign_noDerivatives_eq_zero _ _ _ hn, hn]
  | quartic h _ _ => contradiction
  | marked _ h _ => contradiction

/-- The mass contact receives only the undifferentiated quadratic
branch. Its engineering weight accounts for the inverse scale, so its
price in the incoming mass units is uniform in the depth. -/
theorem nativePositionQuadraticMassContact_weighted_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 ≤ κ) (ha : 0 < a) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (γ : Fin 2 → Bool × Bool) :
    ENNReal.ofReal (nativeJetContactWeight 0 a R (fun _ : Fin 2 => [])) *
      ‖nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR) β ζ μ
        (.inl (γ,none))‖ₑ ≤
      ‖ζ⁻¹‖ₑ * nativeJetMass T κ a R R dirs μ := by
  classical
  by_cases hf : f = 2
  · subst f
    rw [quadraticMassContact_eq]
    split_ifs with hd
    · have hSign := nativePositionQuadraticContactSign_enorm_le β γ (fun _ => []) (fun _ => [])
      have hMass := nativePositionQuadraticContactT_enorm_le T κ R hR hκ μ
      rw [enorm_mul, enorm_mul]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hSign hMass))).trans_eq ?_
      unfold nativeJetContactWeight nativeJetMass
      have hZ : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 := by simp [ordinaryJetOrder]
      simp only [hd, hZ, add_zero, pow_zero, mul_one]
      rw [max_eq_right (by positivity)]
      ac_rfl
    · simp
  · have hd : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (γ,none)) := hf
    simp only [nativePositionContactAmplitude, dite_eq_right hd, enorm_zero, mul_zero, zero_le]

end TiltedIsing.Impl.Reference.Packet7R1
