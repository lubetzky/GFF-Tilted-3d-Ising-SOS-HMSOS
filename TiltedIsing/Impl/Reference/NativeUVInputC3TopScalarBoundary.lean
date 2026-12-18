-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareTopSeries
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import Mathlib.Tactic

/-! # The partial upper shell at arbitrary scalar source order

Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The connected order bound at the upper
boundary has a single source fugacity and the factor `2^(M*(2-m))`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- On the partial top shell the scalar series has the engineering
factor for every source order at least two. The residue of the true
upper cutoff stays in the spatial estimates. -/
theorem nativeUVC3Top_sourceSeries_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M m : ℕ) (hm : 2 ≤ m) (j : Fin m)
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
      ENNReal.ofReal (t^2/t^m)*(2*y^m) := by
  classical
  intro v t B D x y hv hev hpot hline hx
  have hrow (r : ℕ) :
      (∑ χ : Fin m → Bool, ∑ α : Fin 0 → Bool × Bool,
        ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂
          (nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr j)).variation) ≤
      ENNReal.ofReal ((D*V*B^4)^r)*y^m*ENNReal.ofReal (t^2/t^m) := by
    have h := partialTop_degreeSum_le (r := r) (q := m) (by omega)
      L width hL hL₁ hw top M {0} (fun _ => .inr j) κ C 0 V hκ hC le_rfl hV hv hev hpot hline
    let f₀ : ↥({0} : Finset ℕ) := ⟨0, Finset.mem_singleton_self 0⟩
    have he (f : ↥({0} : Finset ℕ)) : f = f₀ :=
      Subtype.ext (Finset.mem_singleton.mp f.property)
    rw [Finset.sum_eq_single f₀ (fun f _ hf => (hf (he f)).elim)
      (fun hf => (hf (Finset.mem_univ _)).elim)] at h
    have hyt : ENNReal.ofReal ((2*D*B^2)^m) = y^m := by
      exact ENNReal.ofReal_pow (p := 2*D*B^2) (by positivity) m
    simp only [zero_add] at h
    change _ ≤ ENNReal.ofReal ((D*V*B^4)^r) *
      ENNReal.ofReal ((2*D*B^2)^m) * ENNReal.ofReal (t^2/t^m) at h
    simpa only [f₀, pow_zero, ENNReal.ofReal_one, one_mul, hyt] using h
  unfold referenceUV_uvScalarSeries
  calc
    _ ≤ ∑' r : ℕ, x^r*y^m*ENNReal.ofReal (t^2/t^m) := by
      apply ENNReal.tsum_le_tsum
      intro r
      refine (mul_le_mul' le_rfl (hrow r)).trans_eq ?_
      have hz : 0 ≤ D*V*B^4 := by positivity
      have hX : x^r = (ENNReal.ofReal γ)^r * ENNReal.ofReal ((D*V*B^4)^r) := by
        unfold x
        rw [ENNReal.ofReal_mul hγ, mul_pow (ENNReal.ofReal γ), ENNReal.ofReal_pow hz]
      simp only [hX, mul_assoc]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, mul_comm _ (ENNReal.ofReal (t^2/t^m))]
      apply mul_le_mul' le_rfl (mul_le_mul' _ le_rfl)
      refine (ENNReal.tsum_le_tsum fun n => pow_le_pow_left' hx n).trans ?_
      rw [ENNReal.tsum_geometric]
      norm_num

/-- The genuine upper-boundary scalar increment at source order at
least two is controlled in the native spatial norm. The subtracted
unit-band coefficient vanishes by connectedness. -/
theorem nativeUVC3TopScalarShellMass_boundary_le_of_shellBudget
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M m : ℕ) (hm : 2 ≤ m)
    (κ C V γ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hV : 0 ≤ V) (hγ : 0 ≤ γ) :
    let v := nativeUVTorusPotential L width hL hw
    let t := (2 : ℝ)^M
    let B := 4*Real.sqrt 1700
    let D := max 1 (C/1700)
    let x := ENNReal.ofReal (γ*(D*V*B^4))
    let y := ENNReal.ofReal (2*D*B^2)
    Continuous v → (∀ z, v (-z) = v z) →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤
      ENNReal.ofReal V →
    (∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹)) →
    x ≤ 1/2 →
    (∑' r, (ENNReal.ofReal γ)^r * nativeUVC3TopScalarShellMass L width hL hw top κ (M+1) M m r) ≤
      ENNReal.ofReal (t^2/t^m)*(2*y^m) := by
  intro v t B D x y hv hev hpot hline hx
  let j : Fin m := ⟨0, by omega⟩
  let slots : Nonempty (Fin 0 ⊕ Fin m) := ⟨.inr j⟩
  have hmass r : nativeUVC3TopScalarShellMass L width hL hw top κ (M+1) M m r =
      nativeUVFamilyMass (f := 0) (fun x => nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x))
        (fun χ α => nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr j)) := by
    unfold nativeUVC3TopScalarShellMass
    have hm' : 0 < m := by omega
    have hmin : min (M+1) M = M := min_eq_right (Nat.le_succ M)
    simp only [ite_true, dite_eq_left hm', hmin, Nat.add_sub_cancel]
    have hz (χ : Fin m → Bool) (α : Fin 0 → Bool × Bool) :=
      nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
        (r := r) (by omega : 2 ≤ r + m) L width hL hw hv M χ α (.inr j)
    congr 1
    funext χ α
    change _ - nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M r χ α (.inr j) = _
    rw [hz, sub_zero]
  simp only [hmass]
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans
    (nativeUVC3Top_sourceSeries_le L width hL hL₁ hw top M m hm j κ C V γ
      hκ hC hV hγ hv hev hpot hline hx)
  unfold nativeUVFamilyMass
  exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
    lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ)

end TiltedIsing.Impl.Reference
