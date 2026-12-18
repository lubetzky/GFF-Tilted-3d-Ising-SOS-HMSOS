-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
import Mathlib.Tactic

/-! # Physical site generators in the weighted quotient chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The moving ultraviolet substitution of one spatial generator is a
two-flavour sum of undifferentiated grid site fields. Passing to the
shell colour convention reverses the quotient site and swaps the
colour. The two scalar factors are independent of the site and the
flavour (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeSpatialGridMap_single
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin (2 * d)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let b := (out j).2
    let scale := if b then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    lastModeSpatialGridMap y rB rW out grid p (Pi.single j 1) =
      scale • ∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (if b then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero (-x) := by
  intro Γ τ volume n f x b scale
  let B := torusFirstStepGeneratorColorEquiv m
  let E := Fin m → ℂ
  let black := f * (n⁻¹ * (rB : ℂ)⁻¹)
  let white := f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹))
  let F := (black • LinearMap.snd ℂ E E).prod (white • LinearMap.fst ℂ E E)
  let L := B.symm.toLinearMap.comp (F.comp B.toLinearMap)
  have hblack (i : Fin m) : L (blackVector i) = white • whiteVector i := by
    apply B.injective
    change B (B.symm (F (B (blackVector i)))) = B (white • whiteVector i)
    rw [B.apply_symm_apply]
    simp [F, B, witnessEndpoint_shellGridBlackCoords, witnessEndpoint_shellGridWhiteCoords]
  have hwhite (i : Fin m) : L (whiteVector i) = black • blackVector i := by
    apply B.injective
    change B (B.symm (F (B (whiteVector i)))) = B (black • blackVector i)
    rw [B.apply_symm_apply]
    simp [F, B, witnessEndpoint_shellGridBlackCoords, witnessEndpoint_shellGridWhiteCoords]
  let field (k : Fin (2 * d)) : GeneratorSpace m := ∑ w : Fin 2,
    let α := if (out k).2 then jetWhiteLabel w else jetBlackLabel w
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero
      (torusFirstStepModeQuotientEquiv T (out k).1)
  change L (((Pi.basisFun ℂ (Fin (2 * d))).constr ℂ field) (Pi.single j 1)) = _
  rw [← Pi.basisFun_apply, Module.Basis.constr_basis, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have he : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have ho : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hwB : infraredLabelFlavor (jetBlackLabel w) = w := by
    fin_cases w <;> decide
  have hwW : infraredLabelFlavor (jetWhiteLabel w) = w := by
    fin_cases w <;> decide
  have hV : volume ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hb : b = true
  · simp only [show (out j).2 = true from hb, hb, ite_true, scale,
      finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge,
      ho, he, ite_false, ite_true, finiteVolumeBBFGridField, hwB, hwW, map_sum, map_smul,
      hwhite, Finset.smul_sum, AddChar.inv_apply', AddChar.map_neg_eq_inv, smul_smul]
    apply Finset.sum_congr rfl
    intro χ _
    congr 1
    change (χ x)⁻¹ * black = (volume * black) * ((χ x)⁻¹ * volume⁻¹)
    field_simp
  · have hb' : b = false := Bool.eq_false_of_not_eq_true hb
    simp only [show (out j).2 = false from hb', hb', Bool.false_eq_true, ite_false, scale,
      finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge,
      ho, he, ite_false, ite_true, finiteVolumeBBFGridField, hwB, hwW, map_sum, map_smul,
      hblack, Finset.smul_sum, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv, smul_smul]
    apply Finset.sum_congr rfl
    intro χ _
    congr 1
    change (χ x * volume⁻¹) * white = (volume⁻¹ * white) * χ x
    ring

/-- Each ordered spatial word maps to a finite sum of site words in the
same field convention as the bare shell. The BBF sign stays with the
word coefficient and the substitution introduces only the product of
the one-leg scales. -/
theorem lastModeSpatialGridMap_word
    {T : RGTorusShape} {d m k : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin k → Fin (2 * d)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let x i := -torusFirstStepModeQuotientEquiv T (out (j i)).1
    let b i := (out (j i)).2
    let scale i := if b i then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
      (ExteriorAlgebra.ιMulti ℂ k (fun i => (Pi.single (j i) 1 : GeneratorSpace d))) =
      (∏ i, scale i) • ∑ w : Fin k → Fin 2, ExteriorAlgebra.ιMulti ℂ k
        (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (if b i then jetBlackLabel (w i) else jetWhiteLabel (w i)) JetMultiIndex.zero (x i)) := by
  intro Γ τ volume n f x b scale
  let field i w := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    (if b i then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero (x i)
  rw [ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def]
  rw [show
    (fun i => lastModeSpatialGridMap y rB rW out grid p (Pi.single (j i) 1)) =
      (fun i => scale i • ∑ w, field i w) from
        funext (fun i => lastModeSpatialGridMap_single y rB rW out grid p (j i))]
  let A := (ExteriorAlgebra.ιMulti ℂ k (M := GeneratorSpace m)).toMultilinearMap
  change A (fun i => scale i • ∑ w, field i w) = _
  rw [A.map_smul_univ, A.map_sum]
  rfl

end TiltedIsing.Impl.Transfer
