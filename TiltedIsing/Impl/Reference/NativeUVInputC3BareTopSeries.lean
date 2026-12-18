-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopGeometric
public import TiltedIsing.Impl.Reference.NativeUVInputC3ConnectedDegree
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityBound
import Mathlib.Tactic

/-! # Summed boundary estimates for the transported partial top -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem partialTop_scale (M : ℕ) :
    referenceUV_uvNormScale (M : ℤ) = ENNReal.ofReal (((2 : ℝ)^M)^2)⁻¹ := by
  unfold referenceUV_uvNormScale
  rw [show -2*(M : ℤ) = -((M : ℤ)*2) by ring, zpow_neg, zpow_mul, zpow_natCast]
  norm_num

private theorem partialTop_degreeSum_le
    {r q : ℕ} (hb : 2 ≤ r+q)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M : ℕ) (E : Finset ℕ) (j : ∀ f : E, Fin f.val ⊕ Fin q)
    (κ C A V : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hV : 0 ≤ V) :
    let v := nativeUVTorusPotential L width hL hw
    let t : ℝ := (2 : ℝ)^M
    let B := A+4*Real.sqrt 1700
    let D := max 1 (C/1700)
    Continuous v → (∀ z, v (-z) = v z) →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
      ENNReal.ofReal V →
    (∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹)) →
    (∑ f : E, ENNReal.ofReal ((A*Real.sqrt t)^f.val) *
      ∑ χ : Fin q → Bool, ∑ α : Fin f.val → Bool × Bool,
        ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
          (nativeUVC3TopCoefficient L width hL hw top M M r χ α (j f)).variation) ≤
      ENNReal.ofReal ((D*V*B^4)^r) * ENNReal.ofReal ((2*D*B^2)^q) * ENNReal.ofReal (t^2/t^q) := by
  intro v t B D hv hev hpot hline
  exact (nativeUVC3TopBareCoefficient_scaledOrder_le hb L width hL hL₁ hw top M E j
    κ C A V hκ hC hA hV hv hev hpot hline).trans
      (nativeUVC3PartialTop_orderBudget_le r q C B V t hC (by positivity) hV)

/-- The full positive-degree connected partial top at orders with at
least two bare vertices is bounded in the dimensionless joint norm.
The retained-degree sum uses the connected support of the actual
signed coefficients. -/
theorem nativeUVC3Top_connectedJointMass_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (κ C A V γ ρ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) :
    let v := nativeUVTorusPotential L width hL hw
    let t : ℝ := (2 : ℝ)^M
    let B := A+4*Real.sqrt 1700
    let D := max 1 (C/1700)
    let x := ENNReal.ofReal (γ*(D*V*B^4))
    let y := ENNReal.ofReal (ρ*(2*D*B^2))
    Continuous v → (∀ z, v (-z) = v z) →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
      ENNReal.ofReal V →
    (∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹)) →
    x ≤ 1/2 → y ≤ 1/2 →
    referenceUV_uvNormScale (M : ℤ) *
      referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ (M : ℤ))
        (fun r q f => if 2 ≤ r+q then
          nativeUVC3TopSteinerInputMass L width hL hw top M M κ (A*Real.sqrt t) r q f else 0) ≤
      4*(x^2+x*y+y^2) := by
  classical
  intro v t B D x y hv hev hpot hline hx hy
  let W := nativeUVC3TopSteinerInputMass L width hL hw top M M κ (A*Real.sqrt t)
  have ht : 0 < t := by positivity
  have hζ : referenceUV_sourceFugacity ρ (M : ℤ) = ENNReal.ofReal (ρ*t) := by
    unfold referenceUV_sourceFugacity t
    rw [zpow_natCast]
  unfold referenceUV_uvJointMass
  rw [hζ, partialTop_scale]
  rw [← ENNReal.tsum_mul_left]
  refine le_trans ?_ (nativeUVC3PartialTop_connectedOrders_le x y hx hy)
  apply ENNReal.tsum_le_tsum
  intro r
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  by_cases hb : 2 ≤ r+q
  swap
  · simp [hb]
  simp only [hb, ite_true]
  let E := (Finset.range (2*r+3)).filter fun f => 2 ≤ f ∧ Even f
  let anchor (f : E) : Fin f.val ⊕ Fin q :=
    finSumFinEquiv.symm ⟨0, by
      have hf := (Finset.mem_filter.mp f.property).2.1
      omega⟩
  have hsupport (f : ℕ) (hf : f ∉ E) : W r q f = 0 := by
    unfold W nativeUVC3TopSteinerInputMass
    split_ifs with hf'
    swap
    · rfl
    have hf₁ : 2*r+2 < f := by
      by_contra! hle
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hf'⟩)
    simp only [nativeUVC3TopCoefficient_eq_zero_of_connectedDegree_lt (by omega : 0 < r+q) hf₁
      L width hL hw hL₁ top M M, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
  have hsum :
      (∑' f, W r q f) =
        ∑ f : E, ENNReal.ofReal ((A*Real.sqrt t)^f.val) *
          ∑ χ : Fin q → Bool, ∑ α : Fin f.val → Bool × Bool,
            ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂
              (nativeUVC3TopCoefficient L width hL hw top M M r χ α (anchor f)).variation := by
    rw [tsum_eq_sum hsupport, ← Finset.sum_coe_sort E (W r q)]
    apply Finset.sum_congr rfl
    intro f _
    unfold W nativeUVC3TopSteinerInputMass
    rw [dite_eq_left (Finset.mem_filter.mp f.property).2]
  rw [ENNReal.tsum_mul_left, hsum]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (partialTop_degreeSum_le hb L width hL hL₁ hw top M E anchor κ C A V hκ hC hA hV
      hv hev hpot hline))).trans_eq ?_
  exact nativeUVC3PartialTop_normalize r q t γ ρ (D*V*B^4) (2*D*B^2) ht hγ hρ
    (by dsimp [D,B]; positivity) (by dsimp [D,B]; positivity)

/-- The four-source series at the actual transported upper cutoff has
its `2^(-2*M)` boundary factor without any incoming field hypothesis.
The source frame is arbitrary, so this can be used in the trace estimate. -/
theorem nativeUVC3Top_fourSourceSeries_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M : ℕ) (j : Fin 4)
    (κ C V γ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hV : 0 ≤ V) (hγ : 0 ≤ γ) :
    let v := nativeUVTorusPotential L width hL hw
    let t : ℝ := (2 : ℝ)^M
    let B := 4*Real.sqrt 1700
    let D := max 1 (C/1700)
    let x := ENNReal.ofReal (γ*(D*V*B^4))
    let y := ENNReal.ofReal (2*D*B^2)
    Continuous v → (∀ z, v (-z) = v z) →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
      ENNReal.ofReal V →
    (∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹)) →
    x ≤ 1/2 →
    referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
      nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr j)) ≤
      referenceUV_uvNormScale (M : ℤ)*(2*y^4) := by
  classical
  intro v t B D x y hv hev hpot hline hx
  have ht : 0 < t := by positivity
  have hscale : ENNReal.ofReal (t^2/t^4) = referenceUV_uvNormScale (M : ℤ) := by
    rw [partialTop_scale]
    congr 1
    change t^2/t^4 = (t^2)⁻¹
    field_simp
  have hrow (r : ℕ) :
      (∑ χ : Fin 4 → Bool, ∑ α : Fin 0 → Bool × Bool,
        ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂
          (nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr j)).variation) ≤
      ENNReal.ofReal ((D*V*B^4)^r)*y^4*referenceUV_uvNormScale (M : ℤ) := by
    have h := partialTop_degreeSum_le (r := r) (q := 4) (by omega)
      L width hL hL₁ hw top M {0} (fun _ => .inr j) κ C 0 V hκ hC le_rfl hV hv hev hpot hline
    let f₀ : ↥({0} : Finset ℕ) := ⟨0, Finset.mem_singleton_self 0⟩
    have he (f : ↥({0} : Finset ℕ)) : f = f₀ :=
      Subtype.ext (Finset.mem_singleton.mp f.property)
    rw [Finset.sum_eq_single f₀ (fun f _ hf => (hf (he f)).elim)
      (fun hf => (hf (Finset.mem_univ _)).elim)] at h
    have hyt : ENNReal.ofReal ((2*D*B^2)^4) = y^4 := by
      exact ENNReal.ofReal_pow (p := 2*D*B^2) (by positivity) 4
    simp only [zero_add] at h
    change _ ≤ ENNReal.ofReal ((D*V*B^4)^r) *
      ENNReal.ofReal ((2*D*B^2)^4) * ENNReal.ofReal (t^2/t^4) at h
    simpa only [f₀, pow_zero, ENNReal.ofReal_one, one_mul, hyt, hscale] using h
  unfold referenceUV_uvScalarSeries
  calc
    _ ≤ ∑' r : ℕ, x^r*y^4*referenceUV_uvNormScale (M : ℤ) := by
      apply ENNReal.tsum_le_tsum
      intro r
      refine (mul_le_mul' le_rfl (hrow r)).trans_eq ?_
      have hz : 0 ≤ D*V*B^4 := by positivity
      have hX : x^r = (ENNReal.ofReal γ)^r * ENNReal.ofReal ((D*V*B^4)^r) := by
        unfold x
        rw [ENNReal.ofReal_mul hγ, mul_pow (ENNReal.ofReal γ), ENNReal.ofReal_pow hz]
      simp only [hX, mul_assoc]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, mul_comm _ (referenceUV_uvNormScale _)]
      apply mul_le_mul' le_rfl (mul_le_mul' _ le_rfl)
      refine (ENNReal.tsum_le_tsum fun n => pow_le_pow_left' hx n).trans ?_
      rw [ENNReal.tsum_geometric]
      norm_num

end TiltedIsing.Impl.Reference
