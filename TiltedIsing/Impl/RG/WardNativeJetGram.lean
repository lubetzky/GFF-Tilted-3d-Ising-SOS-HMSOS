-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
import all TiltedIsing.Impl.Reference.SelectedOrdinaryGramJets
import all TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Unit Gram normalization of the native differentiated placement -/

public section

open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The actual signed native covariance admits unit Gram vectors after
extracting one diagonal factor from each differentiated leg. The factors
are independent of the period, allowing a comparison of signed residual
determinants in the same normalization. -/
theorem wardNativeJet_unitGram
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let σ := c/2
    let R := ((2 : ℝ)^j)⁻¹
    let Γ := (192*c/(Real.pi^2*P.sqrtDisc))*R
    let scale (k : ℕ) := Real.sqrt Γ * (c*R)^k
    let H := PiLp 2 (fun _ : ℤˣ => PiLp 2 (fun _ : {k // k ∈ irModes c L} => ℂ))
    let x (i : Fin q) : ℂ := (-(P.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^(d i).length *
      (scale (d i).length : ℂ)
    let y (k : Fin q) : ℂ := (-(σ : ℂ)⁻¹)^(e k).length * (scale (e k).length : ℂ)
    ∃ A B : Fin q → H, (∀ i, ‖A i‖ ≤ 1) ∧ (∀ k, ‖B k‖ ≤ 1) ∧
      ∀ i k, nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e i k =
        x i * ⟪A i, B k⟫_ℂ * y k := by
  classical
  intro P c σ R Γ scale H x y
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by dsimp only [R]; positivity
  have hΓ : 0 < Γ := by dsimp only [Γ]; positivity [P.sqrtDisc_pos]
  have hs (k : ℕ) : 0 < scale k := by dsimp only [scale]; positivity
  choose A B hAB hA hB using fun w => absorbedTorusShell_coordinateGram P hc hL j hz w
  let α (i : Fin q) : ℤˣ := if χ i then 1 else -1
  let β (k : Fin q) : ℤˣ := if ψ k then 1 else -1
  let x₀ (i : Fin q) := -(σ⁻¹ • u i)
  let y₀ (k : Fin q) := -(σ⁻¹ • v k)
  let du (i : Fin q) := ((d i).count 0, (d i).count 1)
  let ev (k : Fin q) := ((e k).count 0, (e k).count 1)
  let X (i : Fin q) : H := PiLp.single 2 (α i) (A (α i) (du i) (x₀ i))
  let Y (k : Fin q) : H := PiLp.single 2 (β k) (B (β k) (ev k) (y₀ k))
  have hCount (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => fin_cases a <;> simp [List.count_cons] <;> omega
  let U (i : Fin q) := ((scale (d i).length)⁻¹ : ℝ) • X i
  let V (k : Fin q) := ((scale (e k).length)⁻¹ : ℝ) • Y k
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i
    have h := hA (α i) (du i) (x₀ i)
    change ‖A (α i) (du i) (x₀ i)‖ ≤ Real.sqrt Γ * (c*R)^((du i).1+(du i).2) at h
    simp only [du, hCount] at h
    rw [show U i = (scale (d i).length)⁻¹ • X i from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hs _).le)]
    rw [show ‖X i‖ = ‖A (α i) (du i) (x₀ i)‖ from PiLp.norm_single (p := 2) _ _ _]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hs _).le)).trans_eq (inv_mul_cancel₀ (hs _).ne')
  · intro k
    have h := hB (β k) (ev k) (y₀ k)
    change ‖B (β k) (ev k) (y₀ k)‖ ≤ Real.sqrt Γ * (c*R)^((ev k).1+(ev k).2) at h
    simp only [ev, hCount] at h
    rw [show V k = (scale (e k).length)⁻¹ • Y k from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hs _).le)]
    rw [show ‖Y k‖ = ‖B (β k) (ev k) (y₀ k)‖ from PiLp.norm_single (p := 2) _ _ _]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hs _).le)).trans_eq (inv_mul_cancel₀ (hs _).ne')
  · intro i k
    have hT := nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ i) (ψ k) (u i) (v k) (d i) (e k)
    change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e i k = _ at hT
    have hχ : α i = β k ↔ χ i = ψ k := by
      dsimp only [α, β]
      cases χ i <;> cases ψ k <;> decide
    have hPos : x₀ i-y₀ k = σ⁻¹ • (v k-u i) := by
      simp only [x₀, y₀, smul_sub]
      abel
    have hDel :
        x i * ⟪U i, V k⟫_ℂ * y k =
        ((-(P.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^(d i).length) *
          ⟪X i, Y k⟫_ℂ * (-(σ : ℂ)⁻¹)^(e k).length := by
      change _ * ⟪((scale (d i).length)⁻¹ : ℝ) • X i, ((scale (e k).length)⁻¹ : ℝ) • Y k⟫_ℂ * _ = _
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      simp only [x, y, inner_smul_left, inner_smul_right, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
      have hne (k : ℕ) : (scale k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k).ne'
      field_simp [hne]
    rw [hDel, hT]
    dsimp only [X, Y]
    rw [inner_chirality_single, if_congr hχ rfl rfl]
    by_cases hEq : χ i = ψ k
    · simp only [hEq, ite_true]
      have hh := hAB (α i) (du i) (ev k) (x₀ i) (y₀ k)
      rw [show β k = α i from (hχ.mpr hEq).symm, hh, hPos]
      simp only [du, ev, hCount, α, hEq]
      have hf (z : ℂ) (m n : ℕ) :
          z^(m+n) * (-1 : ℂ)^m = (-z)^m * (-1 : ℂ)^n * (-z)^n := by
        rw [pow_add, neg_pow, neg_pow]
        have hh : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow]; simp
        calc
          _ = (z^m * z^n * (-1 : ℂ)^m) * ((-1 : ℂ)^n * (-1 : ℂ)^n) := by simp only [hh, one_pow, mul_one]
          _ = _ := by ring
      rw [hf]
      ac_rfl
    · simp [hEq]

/-- The factors extracted from a black and a white leg have precisely
the native Gram cost times the engineering derivative weights. -/
theorem wardNativeJet_scale_norm
    (D : AdaptedInfraredCutoffData) (j d e : ℕ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let σ := c/2
    let R := ((2 : ℝ)^j)⁻¹
    let Γ := (192*c/(Real.pi^2*P.sqrtDisc))*R
    let scale (k : ℕ) := Real.sqrt Γ * (c*R)^k
    let x : ℂ := (-(P.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^d * (scale d : ℂ)
    let y : ℂ := (-(σ : ℂ)⁻¹)^e * (scale e : ℂ)
    ‖x*y‖ = ((384/Real.pi^2)*R)*(2*R)^(d+e) := by
  intro P c σ R Γ scale x y
  have hc : 0 < c := packet7Radius_pos D
  have hσ : 0 < σ := half_pos hc
  have hR : 0 < R := by dsimp only [R]; positivity
  have hΓ : 0 ≤ Γ := by dsimp only [Γ]; positivity [P.sqrtDisc_pos]
  have hs (k : ℕ) : 0 ≤ scale k := by dsimp only [scale]; positivity
  have hscale : σ⁻¹*(c*R) = 2*R := by
    dsimp only [σ]
    field_simp
  have hΓscale : P.sqrtDisc / σ * Γ = (384/Real.pi^2)*R := by
    dsimp only [Γ, σ]
    field_simp [hc.ne', P.sqrtDisc_pos.ne', Real.pi_ne_zero]
    <;> ring
  dsimp only [x, y]
  simp only [norm_mul, norm_div, norm_neg, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg P.sqrtDisc_pos.le, Real.norm_of_nonneg hσ.le, Real.norm_of_nonneg (hs _)]
  dsimp only [scale]
  calc
    _ = (P.sqrtDisc/σ * (Real.sqrt Γ * Real.sqrt Γ)) *
        ((σ⁻¹*(c*R))^d * (σ⁻¹*(c*R))^e) := by rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [← pow_add, hscale, ← pow_two, Real.sq_sqrt hΓ, hΓscale]

end TiltedIsing.Impl.RG.Weak51.WardMerger
