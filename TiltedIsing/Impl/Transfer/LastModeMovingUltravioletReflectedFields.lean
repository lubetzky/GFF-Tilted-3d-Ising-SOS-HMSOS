-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedShell
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
public import TiltedIsing.Impl.RG.DiracParityColourExchange
import Mathlib.Tactic

/-! # Zero-jet fields under reflection of the ultraviolet character grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped ComplexConjugate

/-- The permutation of the ultraviolet grid that accompanies inversion
of the physical character (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def lastModeUltravioletGridReflection (Γ : AddSubgroup HexCoord) :
    FiniteVolumeBBFGrid Γ ≃ FiniteVolumeBBFGrid Γ where
  toFun a := (criticalFermiExchange a.1, a.2⁻¹)
  invFun a := (criticalFermiExchange a.1, a.2⁻¹)
  left_inv := by rintro ⟨w, χ⟩; fin_cases w <;> simp [criticalFermiExchange]
  right_inv := by rintro ⟨w, χ⟩; fin_cases w <;> simp [criticalFermiExchange]

/-- Exchanging colour and inverting the character preserve each charged
zero-jet Fourier factor at the same site. The black table carries the
inverse volume, which moves with the colour (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletReflectedGrid_siteFields
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ τ' : Fin 2 → AddChar HexCoord ℂ) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (w : Fin 2) (x : HexCoord ⧸ Γ) :
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let V : ℂ := Fintype.card (HexCoord ⧸ Γ)
    finiteVolumeBBFSiteField Γ τ' (finiteVolumeBBFGridField Γ grid')
        (jetBlackLabel (criticalFermiExchange w)) JetMultiIndex.zero x =
      V⁻¹ • diracColourExchange d (finiteVolumeBBFSiteField Γ τ
        (finiteVolumeBBFGridField Γ grid) (jetWhiteLabel w) JetMultiIndex.zero x) ∧
    finiteVolumeBBFSiteField Γ τ' (finiteVolumeBBFGridField Γ grid')
        (jetWhiteLabel (criticalFermiExchange w)) JetMultiIndex.zero x =
      V • diracColourExchange d (finiteVolumeBBFSiteField Γ τ
        (finiteVolumeBBFGridField Γ grid) (jetBlackLabel w) JetMultiIndex.zero x) := by
  classical
  intro grid' V
  have hV : V ≠ 0 := by
    dsimp only [V]
    exact_mod_cast Fintype.card_ne_zero
  have hB (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by
    fin_cases u <;> decide
  have hW (u : Fin 2) : infraredLabelFlavor (jetWhiteLabel u) = u := by
    fin_cases u <;> decide
  let e : Equiv.Perm (AddChar (HexCoord ⧸ Γ) ℂ) :=
    ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  have hgrid (χ : AddChar (HexCoord ⧸ Γ) ℂ) :
      grid'.symm (criticalFermiExchange w, e χ) = grid.symm (w, χ) := by
    rw [Equiv.symm_apply_eq]
    simp [grid', lastModeUltravioletGridReflection, e]
  have hb (u : Fin 2) : (jetBlackLabel u).val % 2 = 0 := by
    simp [jetBlackLabel]
  have hw (u : Fin 2) : (jetWhiteLabel u).val % 2 ≠ 0 := by
    simp [jetWhiteLabel]
  simp only [finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, map_sum, Finset.smul_sum]
  constructor
  · rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [finiteVolumeBBFCharge, finiteVolumeBBFGridField, hB, hW, hb, hw,
      ite_true, ite_false, hgrid, map_smul,
      diracColourExchange_white, smul_smul]
    change ((χ⁻¹ x) * V⁻¹) • blackVector (grid.symm (w, χ)) = _
    rw [mul_comm (χ⁻¹ x)]
  · rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [finiteVolumeBBFCharge, finiteVolumeBBFGridField, hB, hW, hb, hw,
      ite_true, ite_false, hgrid, map_smul,
      diracColourExchange_black, smul_smul]
    change (χ⁻¹)⁻¹ x • whiteVector (grid.symm (w, χ)) =
      (V * (χ x * V⁻¹)) • whiteVector (grid.symm (w, χ))
    rw [inv_inv, mul_left_comm, mul_inv_cancel₀ hV, mul_one]

end TiltedIsing.Impl.Transfer
