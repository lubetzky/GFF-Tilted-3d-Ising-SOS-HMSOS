-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopDegrees
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertexMass
import Mathlib.Tactic

/-! # Partial-top degree bounds in dimensionless units -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem shellReserve_scale (r q : ℕ) (hb : 2 ≤ r+q) (t C A : ℝ) (ht : 0 < t) :
    (C * t⁻¹ / (1700*t))^(r+q-1) *
        ((A+4*Real.sqrt 1700)*Real.sqrt t)^(4*r+2*q) =
      ((C/1700)^(r+q-1) * (A+4*Real.sqrt 1700)^(4*r+2*q)) *
        (t^2 / t^q) := by
  have hc : C*t⁻¹ / (1700*t) = (C/1700)/t^2 := by field_simp [ht.ne']
  have hf : (Real.sqrt t)^(4*r+2*q) = t^(2*r+q) := by
    rw [show 4*r+2*q = 2*(2*r+q) by omega, pow_mul, Real.sq_sqrt ht.le]
  rw [hc, div_pow, mul_pow, hf]
  have hscale : t^(2*r+q) / (t^2)^(r+q-1) = t^2 / t^q := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [← hscale]
  ring

/-- The bare upper-band mass separates the exact scale factor
(2^{M(2-q)}) from the weighted degree sum, even at outgoing degree
zero. The coupling and source factorials remain visible. -/
theorem nativeUVC3TopBareCoefficient_scaledOrder_le
    {r q : ℕ} (hb : 2 ≤ r+q)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M : ℕ) (E : Finset ℕ)
    (j : ∀ f : E, Fin f.val ⊕ Fin q)
    (κ C A V : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hV : 0 ≤ V) :
    let v := nativeUVTorusPotential L width hL hw
    let t : ℝ := (2 : ℝ)^M
    Continuous v → (∀ z, v (-z) = v z) →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
      ENNReal.ofReal V →
    (∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹)) →
    (∑ f : E, ENNReal.ofReal ((A*Real.sqrt t)^f.val) *
      ∑ χ : Fin q → Bool, ∑ α : Fin f.val → Bool × Bool,
        ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
          (nativeUVC3TopCoefficient L width hL hw top M M r χ α (j f)).variation) ≤
      ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
        ENNReal.ofReal (V^r) * (2 : ℝ≥0∞)^q *
        ENNReal.ofReal ((((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)) *
          ((C/1700)^(r+q-1) * (A+4*Real.sqrt 1700)^(4*r+2*q))) *
        ENNReal.ofReal (t^2/t^q) := by
  intro v t hv hev hVmass hline
  let pin (i : Fin (r+q)) := nativeUVC3BareVertexAnchor
    ((finSumFinEquiv (m := r) (n := q)).symm i)
  let Q (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (pin i)).withDensity
    (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
      ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
  have ht : 0 < t := by unfold t; positivity
  have hP : (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂Q i) ≤ ENNReal.ofReal (V^r) := by
    have h := nativeUVC3BareVertex_productMass_eq (r := r) (q := q) L κ v hv
    dsimp only at h
    change (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂Q i) = _ at h
    rw [h, referenceUV_torusPotentialEdgeBudget_eq L κ v hv hev, ENNReal.ofReal_pow hV]
    exact pow_le_pow_left' hVmass _
  have hres : A * Real.sqrt t + 4 * Real.sqrt (1700 * (2 : ℝ)^M) ≤
      (A + 4 * Real.sqrt 1700) * Real.sqrt t := by
    change A * Real.sqrt t + 4 * Real.sqrt (1700*t) ≤ _
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (1700 : ℝ))]
    exact le_of_eq (by ring)
  have H := nativeUVC3TopBareCoefficient_summedDegrees_le hb L width hL hL₁ hw hv
    top M pin E j κ (C*t⁻¹) (A*Real.sqrt t) ((A+4*Real.sqrt 1700)*Real.sqrt t)
    hκ (by positivity) (by positivity) hres hline
  refine H.trans (le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hP) le_rfl) le_rfl) ?_)
  apply le_of_eq
  rw [mul_assoc (((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)),
    shellReserve_scale r q hb t C A ht, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity)]
  simp only [mul_assoc]

end TiltedIsing.Impl.Reference
