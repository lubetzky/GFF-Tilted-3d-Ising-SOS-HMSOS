-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedFields
import Mathlib.Tactic

/-! # Reflection of the actual ultraviolet spatial substitution -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped ComplexConjugate

/-- On the conjugated character grid, reversing the spatial output colours
and their representative radii exchanges the shell generators. The common
scalar is the inverse white-coordinate gauge (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). This uses the same spatial positions and preserves the
order of the exterior word. -/
theorem lastModeSpatialGridMap_reflected
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (rB rW : ℝ) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) :
    let y' (i : Fin 3) := conj (y i)
    let out' j := ((out j).1, !(out j).2)
    let grid' := grid.trans (lastModeUltravioletGridReflection (torusFirstStepModePeriodLattice T))
    lastModeSpatialGridMap y' rW rB out' grid' p =
      (torusFirstStepModeGauge y)⁻¹ • (diracColourExchange d).comp
        (lastModeSpatialGridMap y rB rW out grid p) := by
  intro y' out' grid'
  let Γ := torusFirstStepModePeriodLattice T
  let V : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge y
  have hg : torusFirstStepModeGauge y' = g⁻¹ := by
    have h := (torusFirstStepOrientationCharacter_generators y h₀ h₁ h₂).2
    have h' := (torusFirstStepOrientationCharacter_generators y'
      (by simp [y', h₀]) (by simpa [y'] using h₁) (by simpa [y'] using h₂)).2
    rw [show y' 0 = 1 by simp [y', h₀], mul_one,
      lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂, AddChar.inv_apply',
      h, h₀, mul_one] at h'
    exact h'.symm
  have hN : V = N := congrArg (fun k : ℕ => (k : ℂ))
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hV : V ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfV : f * f = V := by
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hf : f ≠ 0 := fun h => hV (by rw [← hfV, h, zero_mul])
  have hf₁ : V * f⁻¹ = f := by rw [← hfV, mul_assoc, mul_inv_cancel₀ hf, mul_one]
  have hf₂ : f * V⁻¹ = f⁻¹ := by
    rw [← hfV, mul_inv, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  have hg₀ : g ≠ 0 := Complex.exp_ne_zero _
  have hblack (r : ℝ) : V * (f * (N⁻¹ * (r : ℂ)⁻¹)) = f * (r : ℂ)⁻¹ := by
    rw [← hN]
    calc
      _ = (V * V⁻¹) * (f * (r : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hV, one_mul]
  have hwhite (t : ℂ) (r : ℝ) :
      V⁻¹ * (f⁻¹ * (V * (t * (r : ℂ)⁻¹))) = f⁻¹ * (t * (r : ℂ)⁻¹) := by
    calc
      _ = (V⁻¹ * V) * (f⁻¹ * (t * (r : ℂ)⁻¹)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hV, one_mul]
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let τ' := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
  let B (u : Fin 2) (x : HexCoord ⧸ Γ) := finiteVolumeBBFSiteField Γ τ
    (finiteVolumeBBFGridField Γ grid) (jetBlackLabel u) JetMultiIndex.zero x
  let W (u : Fin 2) (x : HexCoord ⧸ Γ) := finiteVolumeBBFSiteField Γ τ
    (finiteVolumeBBFGridField Γ grid) (jetWhiteLabel u) JetMultiIndex.zero x
  let B' (u : Fin 2) (x : HexCoord ⧸ Γ) := finiteVolumeBBFSiteField Γ τ'
    (finiteVolumeBBFGridField Γ grid') (jetBlackLabel u) JetMultiIndex.zero x
  let W' (u : Fin 2) (x : HexCoord ⧸ Γ) := finiteVolumeBBFSiteField Γ τ'
    (finiteVolumeBBFGridField Γ grid') (jetWhiteLabel u) JetMultiIndex.zero x
  let e : Equiv.Perm (Fin 2) := ⟨criticalFermiExchange, criticalFermiExchange,
    by intro u; fin_cases u <;> rfl, by intro u; fin_cases u <;> rfl⟩
  have hW (x : HexCoord ⧸ Γ) :
      (∑ u, W' u x) = V • diracColourExchange d (∑ u, B u x) := by
    rw [← Equiv.sum_comp e]
    simp only [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ =>
      (lastMode_ultravioletReflectedGrid_siteFields Γ τ τ' grid u x).2
  have hB (x : HexCoord ⧸ Γ) :
      (∑ u, B' u x) = V⁻¹ • diracColourExchange d (∑ u, W u x) := by
    rw [← Equiv.sum_comp e]
    simp only [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ =>
      (lastMode_ultravioletReflectedGrid_siteFields Γ τ τ' grid u x).1
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    lastModeSpatialGridMap_single, lastModeSpatialGridMap_single]
  let x := -torusFirstStepModeQuotientEquiv T (out j).1
  cases hb : (out j).2
  · simp only [out', hb, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    change (V * (f * (N⁻¹ * (rW : ℂ)⁻¹))) • (∑ u, B' u x) =
      g⁻¹ • diracColourExchange d ((V⁻¹ * (f⁻¹ * (V * (g * (rW : ℂ)⁻¹)))) • (∑ u, W u x))
    rw [hblack, hwhite, hB, map_smul, smul_smul, smul_smul]
    congr 1
    calc
      _ = (f * V⁻¹) * (rW : ℂ)⁻¹ := by ring
      _ = _ := by rw [hf₂]; field_simp
  · simp only [out', hb, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    change (V⁻¹ * (f⁻¹ * (V * (torusFirstStepModeGauge y' * (rB : ℂ)⁻¹)))) • (∑ u, W' u x) =
      g⁻¹ • diracColourExchange d ((V * (f * (N⁻¹ * (rB : ℂ)⁻¹))) • (∑ u, B u x))
    rw [hwhite, hblack, hW, hg, map_smul, smul_smul, smul_smul]
    congr 1
    calc
      _ = (V * f⁻¹) * (g⁻¹ * (rB : ℂ)⁻¹) := by ring
      _ = _ := by rw [hf₁]; ring

end TiltedIsing.Impl.Transfer
